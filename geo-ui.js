/* Отрисовка и интерфейс геометрии */
(function(){
'use strict';
var $=function(i){return document.getElementById(i)};
var ta=$('src'),cv=$('cv'),st=$('status'),ctx=cv.getContext('2d');
var res=null,lay=null,names=[],cur={text:'',extra:{}},hints=null,view={f:1,tx:0,ty:0},drag=null,tap=null,ptMode=false;
var styles={},sel=null,eqMode=null;
var timer=0,snapTimer=0,hist=[],hi=-1,M=70,S=480,AMB='#b45309';
ta.value='тр ABC\nAB=6см, BC=8см, AC=5см\nD=бис A BC\nI=впис ABC\n\nтр KLM час\nKL=KM, угл LKM=90\nO=опис KLM\nH=выс K LM';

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
/* во время перетаскивания масштаб и рамки фигур не меняем */
function frozen(r,l0){
  return{W:l0.W,H:l0.H,boxes:r.comps.map(function(c,i){return Object.assign({},l0.boxes[i],{c:c});})};
}

function halo(g,t,x,y,font,color){
  g.font=font;g.textAlign='center';g.textBaseline='middle';g.lineJoin='round';g.lineWidth=5;
  g.strokeStyle='rgba(255,255,255,.9)';g.strokeText(t,x,y);g.fillStyle=color;g.fillText(t,x,y);
}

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
  function get(t,o){var k=key(t,o);return it[k]||(it[k]={key:k,t:t,pts:o.pts,tick:cls[k]||0,num:null,name:null});}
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

function segHits(s,r){
  var dx=s[2]-s[0],dy=s[3]-s[1],l=Math.hypot(dx,dy),n=Math.max(1,Math.ceil(l/5));
  for(var i=0;i<=n;i++){var x=s[0]+dx*i/n,y=s[1]+dy*i/n;if(x>=r[0]&&x<=r[2]&&y>=r[1]&&y<=r[3])return true;}
  return false;
}
function sc(k){return styles[k]&&styles[k].c;}

function drawBox(g,b,o){
  var c=b.c,u=b.u;
  function sp(s){var p=c.pts[s];return[b.x+M+(p[0]-b.minx)*u,b.y+M+(b.maxy-p[1])*u];}
  var sx=0,sy=0;
  c.names.forEach(function(s){var p=sp(s);sx+=p[0];sy+=p[1];});
  var cx=sx/c.names.length,cy=sy/c.names.length,edges={};
  var SG=[],PT=[],placed=[];
  c.names.forEach(function(s){var p=sp(s);PT.push({x:p[0],y:p[1],n:s});});
  function addSG(p,q){SG.push([p[0],p[1],q[0],q[1]]);}
  function edgeLine(p,q,k){
    var s=styles[k]||{};
    g.beginPath();g.setLineDash(s.d?[8,6]:[]);g.moveTo(p[0],p[1]);g.lineTo(q[0],q[1]);
    g.strokeStyle=s.c||o.color;g.lineWidth=s.w||o.lw;g.stroke();g.setLineDash([]);
  }

  if(o.grid){
    var st=niceStep(60/u),x0=b.minx-M/u,x1=b.minx+(b.bw-M)/u,y1=b.maxy+M/u,y0=y1-b.bh/u,k;
    g.beginPath();g.strokeStyle='#e3e7ee';g.lineWidth=1;
    for(k=Math.ceil(x0/st);k*st<=x1;k++){var px=b.x+M+(k*st-b.minx)*u;g.moveTo(px,b.y);g.lineTo(px,b.y+b.bh);}
    for(k=Math.ceil(y0/st);k*st<=y1;k++){var py=b.y+M+(b.maxy-k*st)*u;g.moveTo(b.x,py);g.lineTo(b.x+b.bw,py);}
    g.stroke();
  }

  g.lineJoin='round';g.lineCap='round';
  c.circles.forEach(function(ci){
    var q=sp(ci.c),rr=radius(ci,c.pts)*u,prev=null;
    g.beginPath();g.arc(q[0],q[1],rr,0,2*Math.PI);
    g.strokeStyle=o.color;g.lineWidth=Math.max(1.5,o.lw-1);g.stroke();
    for(var i=0;i<=40;i++){
      var a=2*Math.PI*i/40,pt=[q[0]+rr*Math.cos(a),q[1]+rr*Math.sin(a)];
      if(prev)addSG(prev,pt);prev=pt;
    }
  });
  c.polys.forEach(function(pl){
    if(o.fill){
      g.beginPath();pl.forEach(function(s,i){var p=sp(s);if(i)g.lineTo(p[0],p[1]);else g.moveTo(p[0],p[1]);});
      g.closePath();g.save();g.globalAlpha=.09;g.fillStyle=o.color;g.fill();g.restore();
    }
    pl.forEach(function(s,i){
      var z=pl[(i+1)%pl.length],kk='L'+[s,z].sort().join('');
      edges[kk]=1;addSG(sp(s),sp(z));edgeLine(sp(s),sp(z),kk);
    });
  });
  c.segs.forEach(function(sg){
    var p=sp(sg[0]),q=sp(sg[1]),kk='L'+sg.slice().sort().join('');
    edges[kk]=1;addSG(p,q);edgeLine(p,q,kk);
  });
  c.alts.forEach(function(al){
    var B=c.pts[al.B],C=c.pts[al.C],D=c.pts[al.D],bc=[C[0]-B[0],C[1]-B[1]],l2=bc[0]*bc[0]+bc[1]*bc[1]||1e-9;
    var t=((D[0]-B[0])*bc[0]+(D[1]-B[1])*bc[1])/l2;
    if(t>=0&&t<=1)return;
    var from=sp(t<0?al.B:al.C),to=sp(al.D);addSG(from,to);
    g.beginPath();g.setLineDash([6,5]);g.moveTo(from[0],from[1]);g.lineTo(to[0],to[1]);
    g.strokeStyle=o.color;g.lineWidth=Math.max(1.5,o.lw-1);g.stroke();g.setLineDash([]);
  });
  c.marks.forEach(function(mk){
    var P0=sp(mk.at),b2=mk.b;
    if(mk.c){var d1=dist(c.pts[mk.at],c.pts[mk.b]),d2=dist(c.pts[mk.at],c.pts[mk.c]);b2=d2>d1?mk.c:mk.b;}
    var A=sp(mk.a),B=sp(b2),l1=dist(P0,A),l2=dist(P0,B);
    if(l1<14||l2<14)return;
    var s=Math.min(16,l1*.4,l2*.4),ux=(A[0]-P0[0])/l1*s,uy=(A[1]-P0[1])/l1*s,vx=(B[0]-P0[0])/l2*s,vy=(B[1]-P0[1])/l2*s;
    g.beginPath();g.moveTo(P0[0]+ux,P0[1]+uy);g.lineTo(P0[0]+ux+vx,P0[1]+uy+vy);g.lineTo(P0[0]+vx,P0[1]+vy);
    g.strokeStyle=AMB;g.lineWidth=2;g.stroke();
  });
  c.pars.forEach(function(pr){
    [pr.a,pr.b].forEach(function(sg){
      var p=sp(sg[0]),q=sp(sg[1]),l=dist(p,q);
      if(l<30)return;
      var tx=(q[0]-p[0])/l,ty=(q[1]-p[1])/l,nx=-ty,ny=tx,mx=(p[0]+q[0])/2,my=(p[1]+q[1])/2;
      g.beginPath();g.strokeStyle=o.color;g.lineWidth=2;
      for(var i=0;i<pr.n;i++){
        var off=(i-(pr.n-1)/2)*9,ox=mx+tx*off,oy=my+ty*off;
        g.moveTo(ox-tx*4+nx*6,oy-ty*4+ny*6);g.lineTo(ox+tx*3,oy+ty*3);g.lineTo(ox-tx*4-nx*6,oy-ty*4-ny*6);
      }
      g.stroke();
    });
  });

  /* размещение подписей без наложений на линии, точки и другие подписи */
  function place(txt,font,cands,own,color){
    g.font=font;
    var w=g.measureText(txt).width+8,h=(parseFloat((/(\d+)px/.exec(font)||[0,16])[1])||16)+4,best=null;
    for(var i=0;i<cands.length;i++){
      var x=cands[i][0],y=cands[i][1],r=[x-w/2,y-h/2,x+w/2,y+h/2],pen=i*2;
      placed.forEach(function(q){
        var ox=Math.min(r[2],q[2])-Math.max(r[0],q[0]),oy=Math.min(r[3],q[3])-Math.max(r[1],q[1]);
        if(ox>0&&oy>0)pen+=1000+ox*oy;
      });
      SG.forEach(function(s){if(segHits(s,r))pen+=60;});
      PT.forEach(function(p){if(p.n!==own&&p.x>r[0]-3&&p.x<r[2]+3&&p.y>r[1]-3&&p.y<r[3]+3)pen+=200;});
      if(!best||pen<best.pen)best={pen:pen,x:x,y:y,r:r};
      if(pen<=i*2)break;
    }
    placed.push(best.r);
    halo(g,txt,best.x,best.y,font,color);
  }

  var its=items(c),lblQueue=[];
  its.forEach(function(it){
    var label=text(it,o),col=sc(it.key)||AMB;
    if(it.t==='len'){
      var p=sp(it.pts[0]),q=sp(it.pts[1]),mx=(p[0]+q[0])/2,my=(p[1]+q[1])/2,dx=q[0]-p[0],dy=q[1]-p[1],l=Math.hypot(dx,dy)||1;
      var tx=dx/l,ty=dy/l,nx=-ty,ny=tx;
      if(nx*(mx-cx)+ny*(my-cy)<0){nx=-nx;ny=-ny;}
      var isEdge=edges[it.key],d0=it.tick&&isEdge?24:17;
      if(it.tick&&isEdge){
        g.beginPath();g.strokeStyle=sc(it.key)||o.color;g.lineWidth=2;
        for(var i=0;i<it.tick;i++){
          var off=(i-(it.tick-1)/2)*6,cxm=mx+tx*off,cym=my+ty*off;
          g.moveTo(cxm-nx*6,cym-ny*6);g.lineTo(cxm+nx*6,cym+ny*6);
        }
        g.stroke();
      }
      if(label){
        var cands=[];
        [d0,d0+12].forEach(function(dd){[0,.18*l,-.18*l].forEach(function(sh){[1,-1].forEach(function(sd){
          cands.push([mx+nx*dd*sd+tx*sh,my+ny*dd*sd+ty*sh]);
        });});});
        lblQueue.push({txt:label,font:it.name?'italic 600 17px "Times New Roman",serif':'600 16px system-ui,sans-serif',cands:cands,own:null,color:col});
      }
    }else{
      if(!(it.tick||it.name||(o.nums&&it.num)))return;
      var A=sp(it.pts[0]),B=sp(it.pts[1]),C=sp(it.pts[2]);
      var a1=Math.atan2(A[1]-B[1],A[0]-B[0]),a2=Math.atan2(C[1]-B[1],C[0]-B[0]),df=a2-a1;
      while(df>Math.PI)df-=2*Math.PI;while(df<-Math.PI)df+=2*Math.PI;
      var r=Math.min(32,0.4*Math.min(Math.hypot(A[0]-B[0],A[1]-B[1]),Math.hypot(C[0]-B[0],C[1]-B[1])));
      var n=Math.max(1,it.tick);
      g.strokeStyle=col;g.lineWidth=2;
      if(!it.tick&&it.num&&parseFloat(it.num)===90&&Math.abs(Math.abs(df)-Math.PI/2)<1e-4){
        var ux=Math.cos(a1)*r*.7,uy=Math.sin(a1)*r*.7,vx=Math.cos(a2)*r*.7,vy=Math.sin(a2)*r*.7;
        g.beginPath();g.moveTo(B[0]+ux,B[1]+uy);g.lineTo(B[0]+ux+vx,B[1]+uy+vy);g.lineTo(B[0]+vx,B[1]+vy);g.stroke();
      }else{
        for(var j=0;j<n;j++){g.beginPath();g.arc(B[0],B[1],r+j*5,a1,a2,df<0);g.stroke();}
      }
      if(label){
        var am=a1+df/2,rr=r+n*5+12,cands2=[];
        [rr,rr+12].forEach(function(rad){[0,.4,-.4].forEach(function(da){
          cands2.push([B[0]+Math.cos(am+da)*rad,B[1]+Math.sin(am+da)*rad]);
        });});
        lblQueue.push({txt:label,font:it.name?'italic 600 17px "Times New Roman",serif':'600 15px system-ui,sans-serif',cands:cands2,own:null,color:col});
      }
    }
  });

  c.names.forEach(function(s){
    var p=sp(s);
    g.beginPath();g.arc(p[0],p[1],o.lw+1,0,2*Math.PI);g.fillStyle=sc('P'+s)||o.color;g.fill();
  });
  if(o.pn){
    c.names.forEach(function(s){
      var p=sp(s),dx=p[0]-cx,dy=p[1]-cy,l=Math.hypot(dx,dy);
      if(l<1e-6){dx=1;dy=-1;l=Math.SQRT2;}
      var th=Math.atan2(dy,dx),cands=[];
      [19,31].forEach(function(rad){
        [0,30,-30,60,-60,90,-90,120,-120,150,-150,180].forEach(function(dg){
          var a=th+dg*Math.PI/180;cands.push([p[0]+Math.cos(a)*rad,p[1]+Math.sin(a)*rad]);
        });
      });
      place(s,'italic 600 22px "Times New Roman",serif',cands,s,sc('P'+s)||o.color);
    });
  }
  lblQueue.forEach(function(q){place(q.txt,q.font,q.cands,q.own,q.color);});
}
function drawAll(g,o){lay.boxes.forEach(function(b){drawBox(g,b,o)});}

/* подсветка выбранного (в PNG не попадает) */
function drawSel(g){
  if(!sel||!lay)return;
  var b=lay.boxes.filter(function(x){return x.c.names.indexOf(sel.pts[0])>=0})[0];
  if(!b)return;
  g.save();g.lineCap='round';
  if(sel.t==='len'){
    var p=bpt(b,sel.pts[0]),q=bpt(b,sel.pts[1]);
    g.beginPath();g.moveTo(p[0],p[1]);g.lineTo(q[0],q[1]);g.strokeStyle='rgba(37,99,235,.35)';g.lineWidth=12;g.stroke();
  }else if(sel.t==='pt'){
    var p2=bpt(b,sel.pts[0]);
    g.beginPath();g.arc(p2[0],p2[1],13,0,2*Math.PI);g.strokeStyle='rgba(37,99,235,.75)';g.lineWidth=3;g.stroke();
  }else{
    var A=bpt(b,sel.pts[0]),B=bpt(b,sel.pts[1]),C=bpt(b,sel.pts[2]);
    var a1=Math.atan2(A[1]-B[1],A[0]-B[0]),a2=Math.atan2(C[1]-B[1],C[0]-B[0]),df=a2-a1;
    while(df>Math.PI)df-=2*Math.PI;while(df<-Math.PI)df+=2*Math.PI;
    g.beginPath();g.moveTo(B[0],B[1]);g.arc(B[0],B[1],38,a1,a2,df<0);g.closePath();
    g.fillStyle='rgba(37,99,235,.28)';g.fill();
  }
  g.restore();
}

function collect(r){
  var h={};
  r.comps.forEach(function(c){c.names.forEach(function(s){h[s]=[c.pts[s][0],c.pts[s][1]];});});
  return h;
}
function update(){
  var pr=GEOPREP.prep(ta.value),cn=GEOCONS.run(pr.text);
  cur={text:cn.text,extra:cn.extra};
  res=GEO.build(cur.text,cur.extra,{hints:hints});names=pr.names;lay=layout(res);
  var msg=pr.errors.concat(cn.errors,res.errors);
  res.comps.forEach(function(c){if(!c.ok)msg.push('Не получается выполнить: '+c.bad.join('; '))});
  st.textContent=msg.join('\n');
  renderSel();
  paint();
}
function paint(){
  var dpr=window.devicePixelRatio||1,r=cv.getBoundingClientRect();
  if(r.width<2||r.height<2||!lay)return;
  cv.width=Math.round(r.width*dpr);cv.height=Math.round(r.height*dpr);
  ctx.setTransform(dpr,0,0,dpr,0,0);ctx.fillStyle='#fff';ctx.fillRect(0,0,r.width,r.height);
  var f=Math.min((r.width-20)/lay.W,(r.height-20)/lay.H,1.6);
  view={f:f,tx:(r.width-lay.W*f)/2,ty:(r.height-lay.H*f)/2};
  ctx.translate(view.tx,view.ty);ctx.scale(f,f);
  drawAll(ctx,O());drawSel(ctx);
}

/* ---------- геометрия под курсором ---------- */
function toLayout(e){var r=cv.getBoundingClientRect();return[(e.clientX-r.left-view.tx)/view.f,(e.clientY-r.top-view.ty)/view.f];}
function bpt(b,s){var p=b.c.pts[s];return[b.x+M+(p[0]-b.minx)*b.u,b.y+M+(b.maxy-p[1])*b.u];}
function toData(b,l){return[(l[0]-b.x-M)/b.u+b.minx,b.maxy-(l[1]-b.y-M)/b.u];}
function pairsOf(c){
  var pairs=[];
  c.polys.forEach(function(pl){pl.forEach(function(s,i){pairs.push([s,pl[(i+1)%pl.length]]);});});
  c.segs.forEach(function(sg){pairs.push(sg);});
  return pairs;
}
function pick(e){
  if(!lay)return null;
  var l=toLayout(e),best=null,lim=22/view.f;
  lay.boxes.forEach(function(b,bi){
    b.c.names.forEach(function(s){
      var q=bpt(b,s),d=Math.hypot(q[0]-l[0],q[1]-l[1]);
      if(d<lim&&(!best||d<best.d))best={bi:bi,name:s,d:d};
    });
  });
  return best;
}
function hitSide(e){
  if(!lay)return null;
  var l=toLayout(e),best=null,lim=10/view.f;
  lay.boxes.forEach(function(b){
    pairsOf(b.c).forEach(function(pq){
      var A=bpt(b,pq[0]),B=bpt(b,pq[1]),dx=B[0]-A[0],dy=B[1]-A[1],l2=dx*dx+dy*dy||1e-9;
      var t=Math.max(0,Math.min(1,((l[0]-A[0])*dx+(l[1]-A[1])*dy)/l2)),d=Math.hypot(l[0]-(A[0]+t*dx),l[1]-(A[1]+t*dy));
      if(d<lim&&(!best||d<best.d))best={d:d,pts:[pq[0],pq[1]]};
    });
  });
  return best;
}
function freeLetters(n){
  var used={},out=[],i;
  (ta.value.match(/[A-Z]/g)||[]).forEach(function(c){used[c]=1});
  for(i=0;i<26&&out.length<n;i++){var c=String.fromCharCode(65+i);if(!used[c])out.push(c);}
  return out;
}
function freeGreek(){
  var used={},G='αβγδεζηθκλμνξπρστφψω',i;
  (ta.value.match(/[α-ω]/g)||[]).forEach(function(c){used[c]=1});
  for(i=0;i<G.length;i++)if(!used[G[i]])return G[i];
  return null;
}
function addLine(line){
  var base=ta.value.replace(/\s+$/,'');
  ta.value=(base?base+'\n':'')+line;
  update();snap();
}
/* клик по линии — точка на ней, клик рядом с фигурой — отдельная точка в той же фигуре */
function placePoint(e){
  var l=toLayout(e),bi=-1,L=freeLetters(1);
  if(!L.length)return;
  lay.boxes.forEach(function(b,i){if(l[0]>=b.x&&l[0]<=b.x+b.bw&&l[1]>=b.y&&l[1]<=b.y+b.bh)bi=i;});
  if(bi<0)return;
  var b=lay.boxes[bi],c=b.c,best=null,lim=16/view.f;
  pairsOf(c).forEach(function(pq){
    var A=bpt(b,pq[0]),B=bpt(b,pq[1]),dx=B[0]-A[0],dy=B[1]-A[1],l2=dx*dx+dy*dy||1e-9;
    var t=Math.max(0,Math.min(1,((l[0]-A[0])*dx+(l[1]-A[1])*dy)/l2)),px=A[0]+t*dx,py=A[1]+t*dy,d=Math.hypot(l[0]-px,l[1]-py);
    if(d<lim&&(!best||d<best.d))best={d:d,pq:pq,pos:[px,py],t:t};
  });
  var X=L[0],line,pos;
  if(best&&best.t>0.04&&best.t<0.96){line=X+' ∈ '+best.pq[0]+best.pq[1];pos=best.pos;}
  else{
    var near=null,nd=1e18;
    c.names.forEach(function(s){var q=bpt(b,s),d=Math.hypot(q[0]-l[0],q[1]-l[1]);if(d<nd){nd=d;near=s;}});
    line=X+' рядом '+near;pos=l;
  }
  hints=hints||collect(res);
  hints[X]=toData(b,pos);
  addLine(line);
}
function dragTo(e,fast){
  var b=drag.lay0.boxes[drag.bi],l=toLayout(e),pin={};
  pin[drag.name]=toData(b,l);
  drag.pin=pin;
  res=GEO.build(cur.text,cur.extra,{hints:hints,pin:pin,fast:fast});
  hints=collect(res);
  lay=fast?frozen(res,drag.lay0):layout(res);
  paint();
}

/* ---------- выбор элементов ---------- */
function angleAt(v){
  if(!lay)return null;
  var c=null,i,pl;
  lay.boxes.forEach(function(b){if(!c&&b.c.names.indexOf(v)>=0)c=b.c;});
  if(!c)return null;
  for(i=0;i<c.polys.length;i++){
    pl=c.polys[i];var k=pl.indexOf(v);
    if(k>=0){var n=pl.length;return[pl[(k+n-1)%n],v,pl[(k+1)%n]];}
  }
  var ends=[];
  c.segs.forEach(function(sg){if(sg[0]===v)ends.push(sg[1]);else if(sg[1]===v)ends.push(sg[0]);});
  return ends.length>=2?[ends[0],v,ends[1]]:null;
}
function selKey(s){
  if(s.t==='len')return key('len',s);
  if(s.t==='ang')return key('ang',s);
  return 'P'+s.pts[0];
}
function choose(s){
  if(eqMode&&s&&s.t===eqMode.t){
    var line=s.t==='len'?eqMode.pts.join('')+'='+s.pts.join(''):'угл '+eqMode.pts.join('')+'=угл '+s.pts.join('');
    eqMode=null;sel=s;addLine(line);paint();return;
  }
  sel=s;renderSel();paint();
}
function selectPoint(name){
  if(eqMode&&eqMode.t==='ang'){
    var a=angleAt(name);
    if(a){choose({t:'ang',pts:a});return;}
  }
  choose({t:'pt',pts:[name]});
}
function setStyle(patch){
  var k=selKey(sel);
  styles[k]=Object.assign({},styles[k],patch);
  paint();
}
function el(tag,cls,txt){var e=document.createElement(tag);if(cls)e.className=cls;if(txt!=null)e.textContent=txt;return e;}
function btn(txt,fn){var b=el('button','mini',txt);b.onclick=fn;return b;}
function renderSel(){
  var box=$('selBox');box.innerHTML='';
  if(sel&&!lay.boxes.some(function(b){return sel.pts.every(function(p){return b.c.names.indexOf(p)>=0})}))sel=null;
  if(eqMode){
    var w=el('div','selrow','Выбери '+(eqMode.t==='len'?'вторую сторону':'вершину второго угла')+' для равенства с '+(eqMode.t==='len'?eqMode.pts.join(''):'∠'+eqMode.pts.join(''))+'…');
    w.appendChild(btn('Отмена',function(){eqMode=null;renderSel();}));
    box.appendChild(w);
  }
  if(!sel){box.appendChild(el('div','hint','Нажми на сторону или вершину: можно задать длину, градусы, имя, равенство или стиль. Точки можно тащить.'));return;}
  var title=sel.t==='len'?'Сторона '+sel.pts.join(''):sel.t==='ang'?'Угол '+sel.pts.join(''):'Точка '+sel.pts[0];
  box.appendChild(el('div','seltitle',title));
  if(sel.t==='len'||sel.t==='ang'){
    var row=el('div','selrow'),inp=el('input');
    inp.type='text';inp.placeholder=sel.t==='len'?'длина, напр. 5см':'градусы, напр. 60';
    row.appendChild(inp);
    row.appendChild(btn('Задать',function(){
      var v=inp.value.trim();if(!v)return;
      addLine(sel.t==='len'?sel.pts.join('')+'='+v:'угл '+sel.pts.join('')+'='+v);
    }));
    box.appendChild(row);
    var row2=el('div','selrow'),k0=selKey(sel);
    row2.appendChild(btn('Назвать греческой буквой',function(){
      var ex=names.filter(function(n){return n.kind===sel.t&&key(n.kind,n)===k0})[0];
      if(ex){st.textContent='Уже называется «'+ex.name+'»';return;}
      var g=freeGreek();if(!g){st.textContent='Греческие буквы кончились';return;}
      addLine(sel.t==='len'?g+'='+sel.pts.join(''):g+'=угл '+sel.pts.join(''));
    }));
    row2.appendChild(btn('Равна другой…',function(){eqMode={t:sel.t,pts:sel.pts.slice()};renderSel();}));
    box.appendChild(row2);
  }else{
    var a=angleAt(sel.pts[0]);
    if(a){
      var row3=el('div','selrow');
      row3.appendChild(btn('Угол при '+sel.pts[0]+' ('+a.join('')+')',function(){sel={t:'ang',pts:a};renderSel();paint();}));
      box.appendChild(row3);
    }
  }
  // стиль
  var k=selKey(sel),cur0=styles[k]||{},sr=el('div','selrow');
  var col=el('input');col.type='color';col.value=cur0.c||(sel.t==='pt'||sel.t==='len'?O().color:AMB);
  col.oninput=function(){setStyle({c:col.value});};col.onchange=function(){snap();};
  sr.appendChild(el('span','hint','Цвет'));sr.appendChild(col);
  if(sel.t==='len'){
    var wsel=el('select');
    [['','обычная'],['2','тонкая'],['3','средняя'],['5','толстая']].forEach(function(o2){
      var op=el('option',null,o2[1]);op.value=o2[0];if(String(cur0.w||'')===o2[0])op.selected=true;wsel.appendChild(op);
    });
    wsel.onchange=function(){setStyle({w:wsel.value?parseFloat(wsel.value):0});snap();};
    sr.appendChild(wsel);
    var dl=el('label','hint'),dc=el('input');dc.type='checkbox';dc.checked=!!cur0.d;
    dc.onchange=function(){setStyle({d:dc.checked});snap();};
    dl.appendChild(dc);dl.appendChild(document.createTextNode(' пунктир'));sr.appendChild(dl);
  }
  sr.appendChild(btn('Сбросить стиль',function(){delete styles[k];renderSel();paint();snap();}));
  box.appendChild(sr);
}

/* ---------- мышь и касания ---------- */
cv.addEventListener('pointerdown',function(e){
  var p=pick(e);
  tap={x:e.clientX,y:e.clientY,moved:false};
  if(!p){
    if(ptMode){placePoint(e);e.preventDefault();tap=null;}
    return;
  }
  drag={bi:p.bi,name:p.name,lay0:lay,pin:null,started:false};
  cv.setPointerCapture(e.pointerId);e.preventDefault();
});
cv.addEventListener('pointermove',function(e){
  if(tap&&!tap.moved&&Math.hypot(e.clientX-tap.x,e.clientY-tap.y)>4)tap.moved=true;
  if(drag){
    if(!tap||!tap.moved)return;
    if(!drag.started){drag.started=true;if(!hints)hints=collect(res);cv.style.cursor='grabbing';}
    dragTo(e,true);return;
  }
  cv.style.cursor=pick(e)?'grab':(ptMode?'crosshair':(hitSide(e)?'pointer':'default'));
});
function endDrag(e){
  if(drag){
    var d=drag;drag=null;
    if(d.started){drag=d;dragTo(e,false);drag=null;snap();}
    else selectPoint(d.name);
    tap=null;cv.style.cursor='default';return;
  }
  if(tap&&!tap.moved&&!ptMode){
    var s=hitSide(e);
    if(s)choose({t:'len',pts:s.pts});
    else if(!eqMode){sel=null;renderSel();paint();}
  }
  tap=null;
}
cv.addEventListener('pointerup',endDrag);
cv.addEventListener('pointercancel',function(){drag=null;tap=null;update();});
$('ptTool').onclick=function(){
  ptMode=!ptMode;this.classList.toggle('primary',ptMode);
  this.textContent=ptMode?'Кликни по рисунку…':'Ставить точки кликом';
  cv.style.cursor=ptMode?'crosshair':'default';
};

/* ---------- история ---------- */
function state(){return JSON.stringify({t:ta.value,h:hints,s:styles});}
function snap(){
  var s=state();if(hist[hi]===s)return;
  hist=hist.slice(0,hi+1);hist.push(s);
  if(hist.length>200)hist.shift();
  hi=hist.length-1;
}
function restore(i){
  if(i<0||i>=hist.length)return;
  hi=i;var d=JSON.parse(hist[i]);ta.value=d.t;hints=d.h;styles=d.s||{};update();
}
function undo(){clearTimeout(snapTimer);snap();restore(hi-1);}
function redo(){restore(hi+1);}
$('undo').onclick=undo;$('redo').onclick=redo;
document.addEventListener('keydown',function(e){
  if((e.ctrlKey||e.metaKey)&&!e.altKey&&document.activeElement!==null&&document.activeElement.type!=='text'){
    if(e.code==='KeyZ'){e.preventDefault();if(e.shiftKey)redo();else undo();}
    else if(e.code==='KeyY'){e.preventDefault();redo();}
  }else if((e.ctrlKey||e.metaKey)&&!e.altKey&&document.activeElement===ta){
    if(e.code==='KeyZ'){e.preventDefault();if(e.shiftKey)redo();else undo();}
    else if(e.code==='KeyY'){e.preventDefault();redo();}
  }
  if(e.key==='Escape'){eqMode=null;sel=null;renderSel();paint();}
});

/* ---------- ввод ---------- */
ta.addEventListener('input',function(){
  clearTimeout(timer);timer=setTimeout(update,120);
  clearTimeout(snapTimer);snapTimer=setTimeout(snap,600);
});
function insertAtCursor(str){
  var a=ta.selectionStart,z=ta.selectionEnd;
  ta.value=ta.value.slice(0,a)+str+ta.value.slice(z);
  ta.focus();ta.setSelectionRange(a+str.length,a+str.length);
  ta.dispatchEvent(new Event('input'));
}
var CHIPS=['∠','⊥','||','∈','∩','α','β','γ','λ','°'];
CHIPS.forEach(function(c){
  var b=document.createElement('button');b.className='mini';b.textContent=c;
  b.addEventListener('mousedown',function(e){e.preventDefault()});
  b.onclick=function(){insertAtCursor(c);};
  $('chips').appendChild(b);
});
var TPL=[
 ['Треугольник','тр {0}{1}{2}'],
 ['Равнобедренный','тр {0}{1}{2}\n{0}{1}={1}{2}'],
 ['Равносторонний','тр {0}{1}{2}\n{0}{1}={1}{2}={2}{0}'],
 ['Прямоугольный','тр {0}{1}{2}\nугл {0}{1}{2}=90'],
 ['Квадрат','чт {0}{1}{2}{3}\n{0}{1}={1}{2}={2}{3}={3}{0}\nугл {0}{1}{2}=90'],
 ['Прямоугольник','чт {0}{1}{2}{3}\nугл {0}{1}{2}=угл {1}{2}{3}=угл {2}{3}{0}=90'],
 ['Ромб','чт {0}{1}{2}{3}\n{0}{1}={1}{2}={2}{3}={3}{0}'],
 ['Параллелограмм','чт {0}{1}{2}{3}\n{0}{1} пар {2}{3}, {1}{2} пар {3}{0}'],
 ['Трапеция','чт {0}{1}{2}{3}\n{1}{2} пар {3}{0}'],
 ['Равнобедр. трапеция','чт {0}{1}{2}{3}\n{1}{2} пар {3}{0}, {0}{1}={2}{3}'],
 ['Дельтоид','чт {0}{1}{2}{3}\n{0}{1}={0}{3}, {2}{1}={2}{3}'],
 ['Четырёхугольник','чт {0}{1}{2}{3}'],
 ['Отрезок','{0}{1}'],
 ['Окружность','окр {0}{1}\n{0}{1}=3'],
 ['Точка','{0}']
];
TPL.forEach(function(t){
  var b=document.createElement('button');b.className='mini';b.textContent=t[0];
  b.onclick=function(){
    var L=freeLetters(4),txt=t[1].replace(/\{(\d)\}/g,function(m,i){return L[i]});
    var base=ta.value.replace(/\s+$/,'');
    ta.value=(base?base+'\n\n':'')+txt;
    update();snap();ta.scrollTop=ta.scrollHeight;
  };
  $('figs').appendChild(b);
});

/* ---------- сохранение / загрузка ---------- */
$('save').onclick=function(){
  var d={format:'mathdraw-geo',v:2,text:ta.value,hints:hints,styles:styles,opts:O()};
  var blob=new Blob([JSON.stringify(d)],{type:'application/json'});
  var a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download='figure.mathdraw.json';
  document.body.appendChild(a);a.click();a.remove();setTimeout(function(){URL.revokeObjectURL(a.href)},2000);
};
$('loadBtn').onclick=function(){$('loadFile').click();};
$('loadFile').onchange=function(){
  var f=this.files[0];if(!f)return;
  var rd=new FileReader();
  rd.onload=function(){
    try{
      var d=JSON.parse(rd.result);
      if(d.format!=='mathdraw-geo')throw new Error('это не файл MathDraw');
      ta.value=d.text||'';hints=d.hints||null;styles=d.styles||{};sel=null;eqMode=null;
      if(d.opts){
        $('oGrid').checked=!!d.opts.grid;$('oFill').checked=!!d.opts.fill;$('oNums').checked=!!d.opts.nums;
        $('oNames').checked=!!d.opts.pn;$('oColor').value=d.opts.color||'#1f2430';$('oLw').value=String(d.opts.lw||3);
      }
      update();snap();
    }catch(err){st.textContent='Не удалось открыть файл: '+err.message;}
  };
  rd.readAsText(f);this.value='';
};
$('resetPos').onclick=function(){hints=null;update();snap();};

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
update();snap();
})();
