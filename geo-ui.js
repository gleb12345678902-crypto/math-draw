/* Отрисовка и интерфейс геометрии */
(function(){
'use strict';
var $=function(i){return document.getElementById(i)};
var ta=$('src'),cv=$('cv'),st=$('status'),ctx=cv.getContext('2d');
var res=null,lay=null,names=[],timer=0,M=70,S=480,AMB='#b45309';
ta.value='тр ABC\nAB=6см, BC=8см, AC=5см\nD=бис A BC\nI=впис ABC\n\nтр KLM\nKL=KM, ∠LKM=90\nO=опис KLM\nH=выс K LM';

function O(){
  return{grid:$('oGrid').checked,fill:$('oFill').checked,nums:$('oNums').checked,pn:$('oNames').checked,
    color:$('oColor').value,lw:parseFloat($('oLw').value)};
}
function niceStep(raw){
  var p=Math.pow(10,Math.floor(Math.log10(raw))),m=raw/p;
  return(m<1.5?1:m<3.5?2:m<7.5?5:10)*p;
}
function dist(a,b){return Math.hypot(a[0]-b[0],a[1]-b[1]);}
function radius(ci,P){
  if(ci.through)return dist(P[ci.c],P[ci.through]);
  var a=P[ci.tan[0]],b=P[ci.tan[1]],q=P[ci.c],ab=[b[0]-a[0],b[1]-a[1]];
  return Math.abs(ab[0]*(q[1]-a[1])-ab[1]*(q[0]-a[0]))/(Math.hypot(ab[0],ab[1])||1e-9);
}

function layout(r){
  var boxes=[],k=r.comps.length;
  r.comps.forEach(function(c){
    var xs=[],ys=[];
    c.names.forEach(function(s){xs.push(c.pts[s][0]);ys.push(c.pts[s][1])});
    c.circles.forEach(function(ci){
      var q=c.pts[ci.c],rr=radius(ci,c.pts);
      xs.push(q[0]-rr,q[0]+rr);ys.push(q[1]-rr,q[1]+rr);
    });
    var minx=Math.min.apply(null,xs),maxx=Math.max.apply(null,xs),miny=Math.min.apply(null,ys),maxy=Math.max.apply(null,ys);
    var w=maxx-minx,h=maxy-miny,u=Math.max(w,h)>1e-9?S/Math.max(w,h):1;
    boxes.push({c:c,minx:minx,maxy:maxy,u:u,bw:w*u+2*M,bh:h*u+2*M,x:0,y:0});
  });
  var cols=Math.max(1,Math.ceil(Math.sqrt(k))),x=0,y=0,rowH=0,W=0,i;
  for(i=0;i<boxes.length;i++){
    if(i&&i%cols===0){y+=rowH;x=0;rowH=0;}
    boxes[i].x=x;boxes[i].y=y;x+=boxes[i].bw;rowH=Math.max(rowH,boxes[i].bh);W=Math.max(W,x);
  }
  return{boxes:boxes,W:Math.max(W,1),H:Math.max(y+rowH,1)};
}

function halo(g,t,x,y,font,color){
  g.font=font;g.textAlign='center';g.textBaseline='middle';g.lineJoin='round';g.lineWidth=5;
  g.strokeStyle='rgba(255,255,255,.9)';g.strokeText(t,x,y);g.fillStyle=color;g.fillText(t,x,y);
}

/* ключи величин и классы равенств */
function key(t,o){return t==='len'?'L'+o.pts.slice().sort().join(''):'A'+o.pts[1]+[o.pts[0],o.pts[2]].sort().join('');}
function eqClasses(c){
  var par={};
  function f(a){if(par[a]===undefined)par[a]=a;while(par[a]!==a){par[a]=par[par[a]];a=par[a];}return a;}
  c.cons.forEach(function(k){
    if(k.op==='='&&k.b.pts&&k.a.k===1&&k.b.k===1)par[f(key(k.t,k.a))]=f(key(k.t,k.b));
  });
  var groups={};
  Object.keys(par).forEach(function(a){var r=f(a);(groups[r]=groups[r]||[]).push(a);});
  var idx={L:0,A:0},out={};
  Object.keys(groups).forEach(function(r){
    if(groups[r].length<2)return;
    idx[r[0]]++;groups[r].forEach(function(a){out[a]=idx[r[0]];});
  });
  return out;
}
function items(c){
  var cls=eqClasses(c),it={};
  function get(t,o){var k=key(t,o);return it[k]||(it[k]={t:t,pts:o.pts,tick:cls[k]||0,num:null,name:null});}
  c.cons.forEach(function(k){
    if(k.op!=='=')return;
    if(k.b.pts&&k.a.k===1&&k.b.k===1){get(k.t,k.a);get(k.t,k.b);}
    if(k.b.v!==undefined&&k.a.k===1&&k.label)get(k.t,k.a).num=k.label;
  });
  names.forEach(function(n){
    if(c.names.indexOf(n.pts[0])>=0)get(n.kind,{pts:n.pts}).name=n.name;
  });
  return Object.keys(it).map(function(a){return it[a]});
}
function text(it,o){var a=[];if(it.name)a.push(it.name);if(it.num&&o.nums)a.push(it.num);return a.join('=');}

function drawBox(g,b,o){
  var c=b.c,u=b.u;
  function sp(s){var p=c.pts[s];return[b.x+M+(p[0]-b.minx)*u,b.y+M+(b.maxy-p[1])*u];}
  var sx=0,sy=0;
  c.names.forEach(function(s){var p=sp(s);sx+=p[0];sy+=p[1];});
  var cx=sx/c.names.length,cy=sy/c.names.length,edges={};

  if(o.grid){
    var st=niceStep(60/u),x0=b.minx-M/u,x1=b.minx+(b.bw-M)/u,y1=b.maxy+M/u,y0=y1-b.bh/u,k;
    g.beginPath();g.strokeStyle='#e3e7ee';g.lineWidth=1;
    for(k=Math.ceil(x0/st);k*st<=x1;k++){var px=b.x+M+(k*st-b.minx)*u;g.moveTo(px,b.y);g.lineTo(px,b.y+b.bh);}
    for(k=Math.ceil(y0/st);k*st<=y1;k++){var py=b.y+M+(b.maxy-k*st)*u;g.moveTo(b.x,py);g.lineTo(b.x+b.bw,py);}
    g.stroke();
  }

  g.lineJoin='round';g.lineCap='round';
  c.circles.forEach(function(ci){
    var q=sp(ci.c);
    g.beginPath();g.arc(q[0],q[1],radius(ci,c.pts)*u,0,2*Math.PI);
    g.strokeStyle=o.color;g.lineWidth=Math.max(1.5,o.lw-1);g.stroke();
  });
  c.polys.forEach(function(pl){
    g.beginPath();pl.forEach(function(s,i){var p=sp(s);if(i)g.lineTo(p[0],p[1]);else g.moveTo(p[0],p[1]);});
    g.closePath();
    if(o.fill){g.save();g.globalAlpha=.09;g.fillStyle=o.color;g.fill();g.restore();}
    g.strokeStyle=o.color;g.lineWidth=o.lw;g.stroke();
    pl.forEach(function(s,i){edges[[s,pl[(i+1)%pl.length]].sort().join('')]=1;});
  });
  c.segs.forEach(function(sg){
    var p=sp(sg[0]),q=sp(sg[1]);edges[sg.slice().sort().join('')]=1;
    g.beginPath();g.moveTo(p[0],p[1]);g.lineTo(q[0],q[1]);g.strokeStyle=o.color;g.lineWidth=o.lw;g.stroke();
  });
  // продолжение стороны до основания высоты, если оно вне стороны
  c.alts.forEach(function(al){
    var B=c.pts[al.B],C=c.pts[al.C],D=c.pts[al.D],bc=[C[0]-B[0],C[1]-B[1]],l2=bc[0]*bc[0]+bc[1]*bc[1]||1e-9;
    var t=((D[0]-B[0])*bc[0]+(D[1]-B[1])*bc[1])/l2;
    if(t>=0&&t<=1)return;
    var from=sp(t<0?al.B:al.C),to=sp(al.D);
    g.beginPath();g.setLineDash([6,5]);g.moveTo(from[0],from[1]);g.lineTo(to[0],to[1]);
    g.strokeStyle=o.color;g.lineWidth=Math.max(1.5,o.lw-1);g.stroke();g.setLineDash([]);
  });
  // прямые углы построений
  c.marks.forEach(function(mk){
    var P0=sp(mk.at),b2=mk.b;
    if(mk.c){var d1=dist(c.pts[mk.at],c.pts[mk.b]),d2=dist(c.pts[mk.at],c.pts[mk.c]);b2=d2>d1?mk.c:mk.b;}
    var A=sp(mk.a),B=sp(b2),l1=dist(P0,A),l2=dist(P0,B);
    if(l1<14||l2<14)return;
    var s=Math.min(16,l1*.4,l2*.4),ux=(A[0]-P0[0])/l1*s,uy=(A[1]-P0[1])/l1*s,vx=(B[0]-P0[0])/l2*s,vy=(B[1]-P0[1])/l2*s;
    g.beginPath();g.moveTo(P0[0]+ux,P0[1]+uy);g.lineTo(P0[0]+ux+vx,P0[1]+uy+vy);g.lineTo(P0[0]+vx,P0[1]+vy);
    g.strokeStyle=AMB;g.lineWidth=2;g.stroke();
  });

  items(c).forEach(function(it){
    var label=text(it,o);
    if(it.t==='len'){
      var p=sp(it.pts[0]),q=sp(it.pts[1]),mx=(p[0]+q[0])/2,my=(p[1]+q[1])/2,dx=q[0]-p[0],dy=q[1]-p[1],l=Math.hypot(dx,dy)||1;
      var tx=dx/l,ty=dy/l,nx=-ty,ny=tx;
      if(nx*(mx-cx)+ny*(my-cy)<0){nx=-nx;ny=-ny;}
      if(label&&!edges[it.pts.slice().sort().join('')]){
        g.beginPath();g.setLineDash([6,5]);g.moveTo(p[0],p[1]);g.lineTo(q[0],q[1]);
        g.strokeStyle='#6b7385';g.lineWidth=1.5;g.stroke();g.setLineDash([]);
      }
      if(it.tick&&edges[it.pts.slice().sort().join('')]){
        g.beginPath();g.strokeStyle=o.color;g.lineWidth=2;
        for(var i=0;i<it.tick;i++){
          var off=(i-(it.tick-1)/2)*6,cxm=mx+tx*off,cym=my+ty*off;
          g.moveTo(cxm-nx*6,cym-ny*6);g.lineTo(cxm+nx*6,cym+ny*6);
        }
        g.stroke();
      }
      if(label)halo(g,label,mx+nx*(it.tick?24:17),my+ny*(it.tick?24:17),it.name?'italic 600 17px "Times New Roman",serif':'600 16px system-ui,sans-serif',AMB);
    }else{
      if(!(it.tick||it.name||(o.nums&&it.num)))return;
      var A=sp(it.pts[0]),B=sp(it.pts[1]),C=sp(it.pts[2]);
      var a1=Math.atan2(A[1]-B[1],A[0]-B[0]),a2=Math.atan2(C[1]-B[1],C[0]-B[0]),df=a2-a1;
      while(df>Math.PI)df-=2*Math.PI;while(df<-Math.PI)df+=2*Math.PI;
      var r=Math.min(32,0.4*Math.min(Math.hypot(A[0]-B[0],A[1]-B[1]),Math.hypot(C[0]-B[0],C[1]-B[1])));
      var n=Math.max(1,it.tick);
      g.strokeStyle=AMB;g.lineWidth=2;
      if(!it.tick&&it.num&&parseFloat(it.num)===90&&Math.abs(Math.abs(df)-Math.PI/2)<1e-4){
        var ux=Math.cos(a1)*r*.7,uy=Math.sin(a1)*r*.7,vx=Math.cos(a2)*r*.7,vy=Math.sin(a2)*r*.7;
        g.beginPath();g.moveTo(B[0]+ux,B[1]+uy);g.lineTo(B[0]+ux+vx,B[1]+uy+vy);g.lineTo(B[0]+vx,B[1]+vy);g.stroke();
      }else{
        for(var j=0;j<n;j++){g.beginPath();g.arc(B[0],B[1],r+j*5,a1,a2,df<0);g.stroke();}
      }
      if(label){
        var am=a1+df/2,rr=r+n*5+12;
        halo(g,label,B[0]+Math.cos(am)*rr,B[1]+Math.sin(am)*rr,it.name?'italic 600 17px "Times New Roman",serif':'600 15px system-ui,sans-serif',AMB);
      }
    }
  });

  c.names.forEach(function(s){
    var p=sp(s),dx=p[0]-cx,dy=p[1]-cy,l=Math.hypot(dx,dy);
    if(l<1e-6){dx=1;dy=-1;l=Math.SQRT2;}
    g.beginPath();g.arc(p[0],p[1],o.lw+1,0,2*Math.PI);g.fillStyle=o.color;g.fill();
    if(o.pn)halo(g,s,p[0]+dx/l*19,p[1]+dy/l*19,'italic 600 22px "Times New Roman",serif',o.color);
  });
}
function drawAll(g,o){lay.boxes.forEach(function(b){drawBox(g,b,o)});}

function update(){
  var pr=GEOPREP.prep(ta.value),cn=GEOCONS.run(pr.text);
  res=GEO.build(cn.text,cn.extra);names=pr.names;lay=layout(res);
  var msg=pr.errors.concat(cn.errors,res.errors);
  res.comps.forEach(function(c){if(!c.ok)msg.push('Не получается выполнить: '+c.bad.join('; '))});
  st.textContent=msg.join('\n');
  paint();
}
function paint(){
  var dpr=window.devicePixelRatio||1,r=cv.getBoundingClientRect();
  if(r.width<2||r.height<2||!lay)return;
  cv.width=Math.round(r.width*dpr);cv.height=Math.round(r.height*dpr);
  ctx.setTransform(dpr,0,0,dpr,0,0);ctx.fillStyle='#fff';ctx.fillRect(0,0,r.width,r.height);
  var f=Math.min((r.width-20)/lay.W,(r.height-20)/lay.H,1.6);
  ctx.translate((r.width-lay.W*f)/2,(r.height-lay.H*f)/2);ctx.scale(f,f);
  drawAll(ctx,O());
}
ta.addEventListener('input',function(){clearTimeout(timer);timer=setTimeout(update,120);});
Array.prototype.forEach.call(document.querySelectorAll('.opt'),function(e){e.addEventListener('input',paint);e.addEventListener('change',paint);});
new ResizeObserver(paint).observe(cv);

$('png').onclick=function(){
  if(!lay)return;
  var k=Math.max(2,Math.ceil(1600/lay.W)),c=document.createElement('canvas');
  c.width=Math.round(lay.W*k);c.height=Math.round(lay.H*k);
  var g=c.getContext('2d');
  if($('bg').value==='white'){g.fillStyle='#fff';g.fillRect(0,0,c.width,c.height);}
  g.scale(k,k);drawAll(g,O());
  c.toBlob(function(blob){
    var a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download='geometry.png';
    document.body.appendChild(a);a.click();a.remove();setTimeout(function(){URL.revokeObjectURL(a.href)},2000);
  },'image/png');
};
update();
})();
