/* Отрисовка и интерфейс геометрии */
(function(){
'use strict';
var $=function(i){return document.getElementById(i)};
var ta=$('src'),cv=$('cv'),st=$('status'),ctx=cv.getContext('2d');
var res=null,lay=null,names=[],cur={text:'',extra:{}},hints=null,view={f:1,tx:0,ty:0,base:1};
var drag=null,tap=null,marq=null,pan=null,pinch=null,ptMode=false,spaceDown=false;
var styles={},S=[],eqMode=null,boxPos={},labelOff={},lrects=[],zoom={z:1,px:0,py:0},clip='',rotStep='15';
var pts=new Map();
var timer=0,snapTimer=0,hist=[],hi=-1,M=70,SC=480,AMB='#b45309',LS='mathdraw-geo';
var DEFAULT='тр ABC\nAB=6см, BC=8см, AC=5см\nD=бис A BC\nI=впис ABC\n\nтр KLM час\nKL=KM, угл LKM=90\nO=опис KLM\nH=выс K LM\n\nокр1\nR окр1 = 3см';

function O(){
  return{grid:$('oGrid').checked,fill:$('oFill').checked,nums:$('oNums').checked,pn:$('oNames').checked,
    common:$('oScale').checked,color:$('oColor').value,lw:parseFloat($('oLw').value)};
}
function applyOpts(o){
  $('oGrid').checked=!!o.grid;$('oFill').checked=!!o.fill;$('oNums').checked=!!o.nums;
  $('oNames').checked=!!o.pn;$('oScale').checked=!!o.common;$('oColor').value=o.color||'#1f2430';$('oLw').value=String(o.lw||3);
}
function isInt(s){return s.charAt(0)==='_';}
function pn(s){
  if(!isInt(s))return s;
  var d=s.replace(/\D/g,'');
  return /r$/.test(s)?'точка на окр'+d:'центр окр'+d;
}
function pj(a){return a.map(pn).join(a.some(isInt)?'–':'');}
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
  var boxes=[],k=r.comps.length,dims=[],maxd=0,common=$('oScale')&&$('oScale').checked;
  r.comps.forEach(function(c){
    var xs=[],ys=[];
    c.names.forEach(function(s){xs.push(c.pts[s][0]);ys.push(c.pts[s][1])});
    c.circles.forEach(function(ci){
      var q=c.pts[ci.c],rr=radius(ci,c.pts);
      xs.push(q[0]-rr,q[0]+rr);ys.push(q[1]-rr,q[1]+rr);
    });
    var minx=Math.min.apply(null,xs),maxx=Math.max.apply(null,xs),miny=Math.min.apply(null,ys),maxy=Math.max.apply(null,ys);
    var w=maxx-minx,h=maxy-miny;
    dims.push({c:c,minx:minx,maxy:maxy,w:w,h:h});maxd=Math.max(maxd,w,h);
  });
  dims.forEach(function(d){
    var m0=common?maxd:Math.max(d.w,d.h),u=m0>1e-9?SC/m0:1;
    boxes.push({c:d.c,minx:d.minx,maxy:d.maxy,u:u,bw:d.w*u+2*M,bh:d.h*u+2*M,x:0,y:0});
  });
  var cols=Math.max(1,Math.ceil(Math.sqrt(k))),x=0,y=0,rowH=0,W=1,H=1,i;
  for(i=0;i<boxes.length;i++){
    if(i&&i%cols===0){y+=rowH;x=0;rowH=0;}
    boxes[i].x=x;boxes[i].y=y;x+=boxes[i].bw;rowH=Math.max(rowH,boxes[i].bh);
  }
  boxes.forEach(function(b){
    var bp=boxPos[b.c.names[0]];
    if(bp){b.x=bp.x;b.y=bp.y;}
    W=Math.max(W,b.x+b.bw);H=Math.max(H,b.y+b.bh);
  });
  return{boxes:boxes,W:W,H:H};
}
/* во время перетаскивания точки масштаб и рамки фигур не меняем */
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
  var cx=sx/c.names.length,cy=sy/c.names.length,edges={},dots={};
  var SG=[],PT=[],placed=[],lblQueue=[];
  c.names.forEach(function(s){var p=sp(s);PT.push({x:p[0],y:p[1],n:s});});
  c.circles.forEach(function(ci){dots[ci.c]=1;if(ci.rl)dots[ci.through]=1;});
  function addSG(p,q){SG.push([p[0],p[1],q[0],q[1]]);}
  function edgeLine(p,q,k){
    var s=styles[k]||{};
    g.beginPath();g.setLineDash(s.d?[8,6]:[]);g.moveTo(p[0],p[1]);g.lineTo(q[0],q[1]);
    g.strokeStyle=s.c||o.color;g.lineWidth=s.w||o.lw;g.stroke();g.setLineDash([]);
  }

  if(o.grid){
    var st0=niceStep(60/u),x0=b.minx-M/u,x1=b.minx+(b.bw-M)/u,y1=b.maxy+M/u,y0=y1-b.bh/u,k;
    g.beginPath();g.strokeStyle='#e3e7ee';g.lineWidth=1;
    for(k=Math.ceil(x0/st0);k*st0<=x1;k++){var px=b.x+M+(k*st0-b.minx)*u;g.moveTo(px,b.y);g.lineTo(px,b.y+b.bh);}
    for(k=Math.ceil(y0/st0);k*st0<=y1;k++){var py=b.y+M+(b.maxy-k*st0)*u;g.moveTo(b.x,py);g.lineTo(b.x+b.bw,py);}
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
    if(ci.rl&&o.nums){
      var t2=sp(ci.through);
      g.beginPath();g.moveTo(q[0],q[1]);g.lineTo(t2[0],t2[1]);g.strokeStyle=o.color;g.lineWidth=Math.max(1.5,o.lw-1);g.stroke();
      addSG(q,t2);
      var mx=(q[0]+t2[0])/2,my=(q[1]+t2[1])/2,dx=t2[0]-q[0],dy=t2[1]-q[1],l=Math.hypot(dx,dy)||1,nx=-dy/l,ny=dx/l,cd=[];
      [14,26].forEach(function(dd){[1,-1].forEach(function(sd){cd.push([mx+nx*dd*sd,my+ny*dd*sd]);});});
      lblQueue.push({txt:ci.rl,font:'600 16px system-ui,sans-serif',cands:cd,own:null,color:AMB,id:'TR'+ci.id});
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

  function place(txt,font,cands,own,color,id){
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
    var of=(id&&labelOff[id])||{dx:0,dy:0},rr=[best.r[0]+of.dx,best.r[1]+of.dy,best.r[2]+of.dx,best.r[3]+of.dy];
    placed.push(rr);
    if(id)lrects.push({id:id,r:rr});
    halo(g,txt,best.x+of.dx,best.y+of.dy,font,color);
  }

  var its=items(c);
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
        lblQueue.push({txt:label,font:it.name?'italic 600 17px "Times New Roman",serif':'600 16px system-ui,sans-serif',cands:cands,own:null,color:col,id:'T'+it.key});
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
        lblQueue.push({txt:label,font:it.name?'italic 600 17px "Times New Roman",serif':'600 15px system-ui,sans-serif',cands:cands2,own:null,color:col,id:'T'+it.key});
      }
    }
  });

  c.names.forEach(function(s){
    if(isInt(s)&&!dots[s])return;
    var p=sp(s);
    g.beginPath();g.arc(p[0],p[1],isInt(s)?3:o.lw+1,0,2*Math.PI);g.fillStyle=sc('P'+s)||o.color;g.fill();
  });
  if(o.pn){
    c.names.forEach(function(s){
      if(isInt(s))return;
      var p=sp(s),dx=p[0]-cx,dy=p[1]-cy,l=Math.hypot(dx,dy);
      if(l<1e-6){dx=1;dy=-1;l=Math.SQRT2;}
      var th=Math.atan2(dy,dx),cands=[];
      [19,31].forEach(function(rad){
        [0,30,-30,60,-60,90,-90,120,-120,150,-150,180].forEach(function(dg){
          var a=th+dg*Math.PI/180;cands.push([p[0]+Math.cos(a)*rad,p[1]+Math.sin(a)*rad]);
        });
      });
      place(s,'italic 600 22px "Times New Roman",serif',cands,s,sc('P'+s)||o.color,'LP'+s);
    });
  }
  lblQueue.forEach(function(q){place(q.txt,q.font,q.cands,q.own,q.color,q.id);});
}
function drawAll(g,o){lrects.length=0;lay.boxes.forEach(function(b){drawBox(g,b,o)});}

/* подсветка выбранного и рамки (в PNG не попадает) */
function drawSel(g){
  if(!lay)return;
  S.forEach(function(it){
    var b=lay.boxes.filter(function(x){return x.c.names.indexOf(it.pts[0])>=0})[0];
    if(!b)return;
    g.save();g.lineCap='round';
    if(it.t==='len'){
      var p=bpt(b,it.pts[0]),q=bpt(b,it.pts[1]);
      g.beginPath();g.moveTo(p[0],p[1]);g.lineTo(q[0],q[1]);g.strokeStyle='rgba(37,99,235,.35)';g.lineWidth=12;g.stroke();
    }else if(it.t==='pt'){
      var p2=bpt(b,it.pts[0]);
      g.beginPath();g.arc(p2[0],p2[1],13,0,2*Math.PI);g.strokeStyle='rgba(37,99,235,.75)';g.lineWidth=3;g.stroke();
    }else{
      var A=bpt(b,it.pts[0]),B=bpt(b,it.pts[1]),C=bpt(b,it.pts[2]);
      var a1=Math.atan2(A[1]-B[1],A[0]-B[0]),a2=Math.atan2(C[1]-B[1],C[0]-B[0]),df=a2-a1;
      while(df>Math.PI)df-=2*Math.PI;while(df<-Math.PI)df+=2*Math.PI;
      g.beginPath();g.moveTo(B[0],B[1]);g.arc(B[0],B[1],38,a1,a2,df<0);g.closePath();
      g.fillStyle='rgba(37,99,235,.28)';g.fill();
    }
    g.restore();
  });
  if(marq&&marq.on){
    g.save();g.setLineDash([6,4]);g.strokeStyle='#2563eb';g.lineWidth=1.5/view.f;
    g.fillStyle='rgba(37,99,235,.08)';
    var rx=Math.min(marq.x0,marq.x1),ry=Math.min(marq.y0,marq.y1),rw=Math.abs(marq.x1-marq.x0),rh=Math.abs(marq.y1-marq.y0);
    g.fillRect(rx,ry,rw,rh);g.strokeRect(rx,ry,rw,rh);g.restore();
  }
}

function collect(r){
  var h={};
  r.comps.forEach(function(c){c.names.forEach(function(s){h[s]=[c.pts[s][0],c.pts[s][1]];});});
  return h;
}
function ensureHints(){
  var cc=collect(res);
  if(!hints)hints=cc;
  else Object.keys(cc).forEach(function(k){if(!hints[k])hints[k]=cc[k];});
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
  var base=Math.min((r.width-20)/lay.W,(r.height-20)/lay.H,1.6),f=base*zoom.z;
  view={base:base,f:f,tx:(r.width-lay.W*f)/2+zoom.px,ty:(r.height-lay.H*f)/2+zoom.py};
  ctx.translate(view.tx,view.ty);ctx.scale(f,f);
  drawAll(ctx,O());drawSel(ctx);
}
function zoomAt(sx,sy,f){
  if(!lay)return;
  var nz=Math.max(0.2,Math.min(10,zoom.z*f));
  if(nz===zoom.z)return;
  var r=cv.getBoundingClientRect(),l=[(sx-view.tx)/view.f,(sy-view.ty)/view.f],nf=view.base*nz;
  zoom.z=nz;
  zoom.px=sx-l[0]*nf-(r.width-lay.W*nf)/2;
  zoom.py=sy-l[1]*nf-(r.height-lay.H*nf)/2;
  paint();
}
function zoomBy(f){var r=cv.getBoundingClientRect();zoomAt(r.width/2,r.height/2,f);}
function zoomFit(){zoom={z:1,px:0,py:0};paint();}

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
function compOf(name){
  var c=null;
  if(lay)lay.boxes.forEach(function(b){if(!c&&b.c.names.indexOf(name)>=0)c=b.c;});
  return c;
}
function compsOf(list){
  var out=[];
  list.forEach(function(it){var c=compOf(it.pts[0]);if(c&&out.indexOf(c)<0)out.push(c);});
  return out;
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
function hitLabel(e){
  var l=toLayout(e),i,r;
  for(i=lrects.length-1;i>=0;i--){
    r=lrects[i].r;
    if(l[0]>=r[0]&&l[0]<=r[2]&&l[1]>=r[1]&&l[1]<=r[3])return lrects[i].id;
  }
  return null;
}
function hitSide(e){
  if(!lay)return null;
  var l=toLayout(e),best=null,lim=10/view.f;
  lay.boxes.forEach(function(b,bi){
    pairsOf(b.c).forEach(function(pq){
      var A=bpt(b,pq[0]),B=bpt(b,pq[1]),dx=B[0]-A[0],dy=B[1]-A[1],l2=dx*dx+dy*dy||1e-9;
      var t=Math.max(0,Math.min(1,((l[0]-A[0])*dx+(l[1]-A[1])*dy)/l2)),d=Math.hypot(l[0]-(A[0]+t*dx),l[1]-(A[1]+t*dy));
      if(d<lim&&(!best||d<best.d))best={d:d,pts:[pq[0],pq[1]],bi:bi};
    });
  });
  return best;
}
function hitPoly(e){
  if(!lay)return -1;
  var l=toLayout(e),found=-1;
  lay.boxes.forEach(function(b,bi){
    b.c.polys.forEach(function(pl){
      var inside=false,n=pl.length;
      for(var i=0,j=n-1;i<n;j=i++){
        var a=bpt(b,pl[i]),c=bpt(b,pl[j]);
        if(((a[1]>l[1])!==(c[1]>l[1]))&&(l[0]<(c[0]-a[0])*(l[1]-a[1])/(c[1]-a[1])+a[0]))inside=!inside;
      }
      if(inside)found=bi;
    });
  });
  return found;
}
function freeLetters(n){
  var used={},out=[],i;
  (ta.value.match(/[A-Z]/g)||[]).forEach(function(c){used[c]=1});
  for(i=0;i<26&&out.length<n;i++){var c=String.fromCharCode(65+i);if(!used[c])out.push(c);}
  return out;
}
var GR='αβγδεζηθκλμνξπρστφψω';
function freeGreek(){
  var used={},i;
  (ta.value.match(/[α-ω]/g)||[]).forEach(function(c){used[c]=1});
  for(i=0;i<GR.length;i++)if(!used[GR[i]])return GR[i];
  return null;
}
function addLine(line){
  var base=ta.value.replace(/\s+$/,'');
  ta.value=(base?base+'\n':'')+line;
  update();snap();
}
/* удаление условий по условию pred(текст условия) */
function removeWhere(pred){
  var out=[];
  ta.value.split('\n').forEach(function(line){
    var prot=line.replace(/(\d),(\d)/g,'$1\u0001$2');
    var parts=prot.split(/\s*[;,]\s*/).map(function(p){return p.replace(/\u0001/g,',')});
    var keep=parts.filter(function(p){return !pred(p);});
    if(keep.length===parts.length)out.push(line);
    else if(keep.length)out.push(keep.join(', '));
  });
  ta.value=out.join('\n');
}
function predFor(it){
  if(it.t==='pt'){
    if(isInt(it.pts[0])){
      var d=it.pts[0].replace(/\D/g,''),re=new RegExp('окр\\s*'+d+'(?!\\d)','i');
      return function(p){return re.test(p);};
    }
    return function(p){return p.indexOf(it.pts[0])>=0;};
  }
  var a=it.pts.join(''),b=it.pts.slice().reverse().join('');
  if(it.t==='len')return function(p){
    var s=p.replace(/\s+/g,'');
    if(/^(тр|чт|мн|фиг|tri|quad|poly)/i.test(s)||/уг|∠|angle/i.test(s))return false;
    return s.indexOf(a)>=0||s.indexOf(b)>=0;
  };
  return function(p){
    var s=p.replace(/\s+/g,'');
    return /уг|∠|angle/i.test(s)&&(s.indexOf(a)>=0||s.indexOf(b)>=0);
  };
}
function replaceValue(it){
  var a=it.pts.join(''),b=it.pts.slice().reverse().join('');
  removeWhere(function(p){
    var s=p.replace(/\s+/g,'');
    if(it.t==='len')return(s.indexOf(a+'=')===0||s.indexOf(b+'=')===0)&&/^[A-Z]{2}=[0-9.,]+[a-zа-я]*$/i.test(s);
    return/^(∠|угл|угол|уг|angle)[A-Z]{3}=[0-9.,]+$/i.test(s)&&(s.indexOf(a)>=0||s.indexOf(b)>=0);
  });
}
function deleteSel(){
  if(!S.length)return;
  S.forEach(function(it){removeWhere(predFor(it));});
  S=[];update();snap();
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
  if(best&&best.t>0.04&&best.t<0.96&&!isInt(best.pq[0])&&!isInt(best.pq[1])){line=X+' ∈ '+best.pq[0]+best.pq[1];pos=best.pos;}
  else{
    var near=null,nd=1e18;
    c.names.forEach(function(s){if(isInt(s))return;var q=bpt(b,s),d=Math.hypot(q[0]-l[0],q[1]-l[1]);if(d<nd){nd=d;near=s;}});
    if(!near){st.textContent='Рядом нет именованной точки, к которой можно привязать новую';return;}
    line=X+' рядом '+near;pos=l;
  }
  ensureHints();
  hints[X]=toData(b,pos);
  addLine(line);
}
/* тащим точку; цель зажимается в рамку фигуры, чтобы ничего не «улетало» */
function dragTo(e,fast){
  var b=drag.lay0.boxes[drag.bi],l=toLayout(e),pin={};
  l[0]=Math.max(b.x+10,Math.min(b.x+b.bw-10,l[0]));
  l[1]=Math.max(b.y+10,Math.min(b.y+b.bh-10,l[1]));
  pin[drag.name]=toData(b,l);
  drag.pin=pin;
  res=GEO.build(cur.text,cur.extra,{hints:hints,pin:pin,fast:fast});
  hints=collect(res);
  lay=fast?frozen(res,drag.lay0):layout(res);
  paint();
}
function moveFig(e){
  var d=drag,b0=d.lay0.boxes[d.bi],l=toLayout(e);
  var nx=d.x0+l[0]-d.l0[0],ny=d.y0+l[1]-d.l0[1];
  nx=Math.max(0,Math.min(nx,Math.max(0,d.lay0.W-b0.bw)));
  ny=Math.max(0,Math.min(ny,Math.max(0,d.lay0.H-b0.bh)));
  boxPos[b0.c.names[0]]={x:nx,y:ny};
  lay=layout(res);lay.W=d.lay0.W;lay.H=d.lay0.H;
  paint();
}
function moveLbl(e){
  var d=drag,l=toLayout(e);
  labelOff[d.id]={dx:d.off0.dx+l[0]-d.l0[0],dy:d.off0.dy+l[1]-d.l0[1]};
  paint();
}

/* ---------- поворот ---------- */
function rotateComps(comps,ang){
  if(!comps.length)return;
  ensureHints();
  var cs=Math.cos(ang),sn=Math.sin(ang);
  comps.forEach(function(c){
    var cx=0,cy=0;
    c.names.forEach(function(s){cx+=hints[s][0];cy+=hints[s][1];});
    cx/=c.names.length;cy/=c.names.length;
    c.names.forEach(function(s){
      var dx=hints[s][0]-cx,dy=hints[s][1]-cy;
      hints[s]=[cx+dx*cs-dy*sn,cy+dx*sn+dy*cs];
    });
  });
  update();snap();
}
function alignSide(it,vert){
  var c=compOf(it.pts[0]);if(!c)return;
  var p=c.pts[it.pts[0]],q=c.pts[it.pts[1]],a=Math.atan2(q[1]-p[1],q[0]-p[0]),d=(vert?Math.PI/2:0)-a;
  while(d>Math.PI/2)d-=Math.PI;
  while(d<=-Math.PI/2)d+=Math.PI;
  rotateComps([c],d);
}
function rotateSeg(it,ang){
  var c=compOf(it.pts[0]);if(!c)return;
  ensureHints();
  var p=hints[it.pts[0]],q=hints[it.pts[1]],dx=q[0]-p[0],dy=q[1]-p[1],cs=Math.cos(ang),sn=Math.sin(ang),pin={};
  pin[it.pts[1]]=[p[0]+dx*cs-dy*sn,p[1]+dx*sn+dy*cs];
  res=GEO.build(cur.text,cur.extra,{hints:hints,pin:pin});
  hints=collect(res);lay=layout(res);
  renderSel();paint();snap();
}

/* ---------- выбор элементов ---------- */
function angleAt(v){
  if(!lay||isInt(v))return null;
  var c=compOf(v),i,pl;
  if(!c)return null;
  for(i=0;i<c.polys.length;i++){
    pl=c.polys[i];var k=pl.indexOf(v);
    if(k>=0){var n=pl.length;return[pl[(k+n-1)%n],v,pl[(k+1)%n]];}
  }
  var ends=[];
  c.segs.forEach(function(sg){if(sg[0]===v)ends.push(sg[1]);else if(sg[1]===v)ends.push(sg[0]);});
  ends=ends.filter(function(x){return !isInt(x);});
  return ends.length>=2?[ends[0],v,ends[1]]:null;
}
function selKey(s){
  if(s.t==='len')return key('len',s);
  if(s.t==='ang')return key('ang',s);
  return 'P'+s.pts[0];
}
function one(){return S.length===1?S[0]:null;}
function choose(s,add){
  if(eqMode&&s&&s.t===eqMode.t&&!add&&!s.pts.some(isInt)){
    var line=s.t==='len'?eqMode.pts.join('')+'='+s.pts.join(''):'угл '+eqMode.pts.join('')+'=угл '+s.pts.join('');
    eqMode=null;S=[s];addLine(line);paint();return;
  }
  if(add){
    var k=selKey(s),idx=-1;
    S.forEach(function(o,i){if(selKey(o)===k)idx=i;});
    if(idx>=0)S.splice(idx,1);else S.push(s);
  }else S=[s];
  renderSel();paint();
}
function selectPoint(name,add){
  if(eqMode&&eqMode.t==='ang'){
    var a=angleAt(name);
    if(a){choose({t:'ang',pts:a});return;}
  }
  choose({t:'pt',pts:[name]},add);
}
function selectRect(m,add){
  var x0=Math.min(m.x0,m.x1),x1=Math.max(m.x0,m.x1),y0=Math.min(m.y0,m.y1),y1=Math.max(m.y0,m.y1);
  var out=add?S.slice():[];
  function has(it){var k=selKey(it);return out.some(function(o){return selKey(o)===k;});}
  lay.boxes.forEach(function(b){
    var inn={};
    b.c.names.forEach(function(s){
      var q=bpt(b,s);
      if(q[0]>=x0&&q[0]<=x1&&q[1]>=y0&&q[1]<=y1){
        inn[s]=1;var it={t:'pt',pts:[s]};if(!has(it))out.push(it);
      }
    });
    pairsOf(b.c).forEach(function(pq){
      if(inn[pq[0]]&&inn[pq[1]]){var it={t:'len',pts:[pq[0],pq[1]]};if(!has(it))out.push(it);}
    });
  });
  S=out;eqMode=null;renderSel();paint();
}
function selectAll(){
  var out=[];
  lay.boxes.forEach(function(b){
    b.c.names.forEach(function(s){out.push({t:'pt',pts:[s]});});
    pairsOf(b.c).forEach(function(pq){out.push({t:'len',pts:[pq[0],pq[1]]});});
  });
  S=out;eqMode=null;renderSel();paint();
}
function setStyle(patch){
  S.forEach(function(it){
    var k=selKey(it),p=patch;
    if(it.t!=='len')p={c:patch.c};
    if(it.t==='len'||patch.c!==undefined)styles[k]=Object.assign({},styles[k],p);
  });
  paint();
}
function el(tag,cls,txt){var e=document.createElement(tag);if(cls)e.className=cls;if(txt!=null)e.textContent=txt;return e;}
function btn(txt,fn){var b=el('button','mini',txt);b.onclick=fn;return b;}
function stepVal(){var v=parseFloat(String(rotStep).replace(',','.'));return isNaN(v)?15:v;}
function renderSel(){
  var box=$('selBox');box.innerHTML='';
  if(lay)S=S.filter(function(it){return lay.boxes.some(function(b){return it.pts.every(function(p){return b.c.names.indexOf(p)>=0;});});});
  if(eqMode){
    var w=el('div','selrow','Выбери '+(eqMode.t==='len'?'вторую сторону':'вершину второго угла')+' для равенства с '+(eqMode.t==='len'?eqMode.pts.join(''):'∠'+eqMode.pts.join(''))+'…');
    w.appendChild(btn('Отмена',function(){eqMode=null;renderSel();}));
    box.appendChild(w);
  }
  if(!S.length){
    box.appendChild(el('div','hint','Нажми на сторону или вершину, или обведи рамкой несколько объектов (Shift добавляет). Перетаскивай точку, сторону (всю фигуру) или подпись.'));
    return;
  }
  var sel=one();
  if(sel){
    var inter=sel.pts.some(isInt);
    var title=sel.t==='len'?'Сторона '+pj(sel.pts):sel.t==='ang'?'Угол '+pj(sel.pts):'Точка: '+pn(sel.pts[0]);
    box.appendChild(el('div','seltitle',title));
    if(inter&&sel.t!=='pt'){
      box.appendChild(el('div','hint','Для радиуса окружности напиши в условиях: R окр1 = 5'));
    }else if(sel.t==='len'||sel.t==='ang'){
      var row=el('div','selrow'),inp=el('input');
      inp.type='text';inp.placeholder=sel.t==='len'?'длина, напр. 5см':'градусы, напр. 60';
      row.appendChild(inp);
      row.appendChild(btn('Задать',function(){
        var v=inp.value.trim();if(!v)return;
        replaceValue(sel);
        addLine(sel.t==='len'?sel.pts.join('')+'='+v:'угл '+sel.pts.join('')+'='+v);
      }));
      box.appendChild(row);
      var row2=el('div','selrow'),k0=selKey(sel);
      row2.appendChild(btn('Назвать греческой буквой',function(){
        var ex=names.filter(function(n){return n.kind===sel.t&&key(n.kind,n)===k0;})[0];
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
        row3.appendChild(btn('Угол при '+sel.pts[0]+' ('+a.join('')+')',function(){S=[{t:'ang',pts:a}];renderSel();paint();}));
        box.appendChild(row3);
      }
    }
  }else{
    var np=0,ns=0;
    S.forEach(function(it){if(it.t==='pt')np++;else if(it.t==='len')ns++;});
    box.appendChild(el('div','seltitle','Выбрано: '+np+' точек, '+ns+' сторон'));
    var sides=S.filter(function(it){return it.t==='len'&&!it.pts.some(isInt);});
    if(sides.length>=2){
      var gr=el('div','selrow');
      gr.appendChild(btn('Стороны равны',function(){addLine(sides.map(function(s){return s.pts.join('');}).join('='));}));
      gr.appendChild(btn('Стороны параллельны',function(){
        var ls=[];for(var i=0;i<sides.length-1;i++)ls.push(sides[i].pts.join('')+' пар '+sides[i+1].pts.join(''));
        addLine(ls.join(', '));
      }));
      box.appendChild(gr);
    }
  }
  // поворот
  var rr=el('div','selrow'),step=el('input');
  step.type='text';step.value=rotStep;step.style.maxWidth='56px';step.oninput=function(){rotStep=step.value;};
  rr.appendChild(el('span','hint','Поворот, °'));rr.appendChild(step);
  rr.appendChild(btn('фигуру ↺',function(){rotateComps(compsOf(S),stepVal()*Math.PI/180);}));
  rr.appendChild(btn('фигуру ↻',function(){rotateComps(compsOf(S),-stepVal()*Math.PI/180);}));
  box.appendChild(rr);
  if(sel&&sel.t==='len'){
    var r2=el('div','selrow');
    r2.appendChild(btn('Выровнять ─',function(){alignSide(sel,false);}));
    r2.appendChild(btn('Выровнять │',function(){alignSide(sel,true);}));
    box.appendChild(r2);
    var r3=el('div','selrow');
    r3.appendChild(btn('отрезок ↺ (вокруг '+pn(sel.pts[0])+')',function(){rotateSeg(sel,stepVal()*Math.PI/180);}));
    r3.appendChild(btn('отрезок ↻',function(){rotateSeg(sel,-stepVal()*Math.PI/180);}));
    r3.appendChild(btn('⇄ центр',function(){sel.pts.reverse();renderSel();}));
    box.appendChild(r3);
  }
  // стиль
  var first=S[0],cur0=styles[selKey(first)]||{},sr=el('div','selrow'),hasLen=S.some(function(it){return it.t==='len';});
  var col=el('input');col.type='color';col.value=cur0.c||(first.t==='ang'?AMB:O().color);
  col.oninput=function(){setStyle({c:col.value});};col.onchange=function(){snap();};
  sr.appendChild(el('span','hint','Цвет'));sr.appendChild(col);
  if(hasLen){
    var wsel=el('select');
    [['','обычная'],['2','тонкая'],['3','средняя'],['5','толстая']].forEach(function(o2){
      var op=el('option',null,o2[1]);op.value=o2[0];if(String(cur0.w||'')===o2[0])op.selected=true;wsel.appendChild(op);
    });
    wsel.onchange=function(){setStyle({c:undefined,w:wsel.value?parseFloat(wsel.value):0});snap();};
    sr.appendChild(wsel);
    var dl=el('label','hint'),dc=el('input');dc.type='checkbox';dc.checked=!!cur0.d;
    dc.onchange=function(){setStyle({c:undefined,d:dc.checked});snap();};
    dl.appendChild(dc);dl.appendChild(document.createTextNode(' пунктир'));sr.appendChild(dl);
  }
  sr.appendChild(btn('Сбросить стиль',function(){S.forEach(function(it){delete styles[selKey(it)];});renderSel();paint();snap();}));
  box.appendChild(sr);
  var dr=el('div','selrow');
  dr.appendChild(btn('Удалить (Del)',deleteSel));
  dr.appendChild(btn('Копировать (Ctrl+C)',function(){copySel();}));
  box.appendChild(dr);
}

/* ---------- буфер обмена фигур ---------- */
function copySel(){
  if(!S.length)return false;
  var N={},out=[];
  compsOf(S).forEach(function(c){c.names.forEach(function(n){N[n]=1;});});
  ta.value.split('\n').forEach(function(line){
    var prot=line.replace(/(\d),(\d)/g,'$1\u0001$2');
    prot.split(/\s*[;,]\s*/).forEach(function(p){
      var core=/окр/i.test(p)?p.replace(/^\s*(R|r|d|радиус|рад|диам)\s*\(?/i,''):p;
      var up=core.match(/[A-Z]/g)||[],cm=p.match(/окр\s*\d+/gi)||[];
      if(!up.length&&!cm.length)return;
      var ok=up.every(function(ch){return N[ch];})&&cm.every(function(x){return N['_'+x.replace(/\D/g,'')];});
      if(ok)out.push(p.replace(/\u0001/g,','));
    });
  });
  clip=out.join('\n');
  try{if(navigator.clipboard)navigator.clipboard.writeText(clip);}catch(e){}
  st.textContent='Скопировано условий: '+out.length;
  return true;
}
function pasteText(txt){
  if(!txt||!txt.trim())return;
  var used={},gused={},map={},gmap={},cused={},cmap={},free=[],gfree=[],i;
  (ta.value.match(/[A-Z]/g)||[]).forEach(function(c){used[c]=1;});
  (ta.value.match(/[α-ω]/g)||[]).forEach(function(c){gused[c]=1;});
  (ta.value.match(/окр\s*\d+/gi)||[]).forEach(function(x){cused[parseInt(x.replace(/\D/g,''),10)]=1;});
  (ta.value.match(/окр\s*[A-Z]{2}/gi)||[]).forEach(function(){var j=1;while(cused[j])j++;cused[j]=1;});
  for(i=0;i<26;i++){var ch=String.fromCharCode(65+i);if(!used[ch])free.push(ch);}
  for(i=0;i<GR.length;i++)if(!gused[GR[i]])gfree.push(GR[i]);
  function nid(){var j=1;while(cused[j])j++;cused[j]=1;return j;}
  var out=txt.replace(/окр(\s*)(\d+)/gi,function(m,sp,d){
    d=parseInt(d,10);if(!cmap[d])cmap[d]=nid();return 'окр'+sp+cmap[d];
  });
  out=out.replace(/[A-Z]/g,function(ch,off,str){
    if(ch==='R'&&/^R\s*\(?\s*окр/i.test(str.slice(off)))return ch;
    if(!map[ch])map[ch]=free.shift()||ch;
    return map[ch];
  }).replace(/[α-ω]/g,function(ch){
    if(!gmap[ch])gmap[ch]=gfree.shift()||ch;
    return gmap[ch];
  });
  addLine(out);
}
function doPaste(){
  var fallback=function(){pasteText(clip);};
  try{
    if(navigator.clipboard&&navigator.clipboard.readText){
      navigator.clipboard.readText().then(function(t){if(t&&t.trim())pasteText(t);else fallback();},fallback);
      return;
    }
  }catch(e){}
  fallback();
}

/* ---------- мышь и касания ---------- */
function cvPoint(p){var r=cv.getBoundingClientRect();return[p.x-r.left,p.y-r.top];}
function pinchInfo(){
  var a=Array.from(pts.values()),p=cvPoint(a[0]),q=cvPoint(a[1]);
  return{d:Math.hypot(p[0]-q[0],p[1]-q[1])||1,mx:(p[0]+q[0])/2,my:(p[1]+q[1])/2};
}
function startMoveCand(e,bi){
  var b=lay.boxes[bi];
  drag={kind:'mv',bi:bi,lay0:lay,l0:toLayout(e),x0:b.x,y0:b.y,started:false};
}
cv.addEventListener('pointerdown',function(e){
  pts.set(e.pointerId,{x:e.clientX,y:e.clientY});
  try{cv.setPointerCapture(e.pointerId);}catch(err){}
  if(pts.size===2){drag=null;tap=null;marq=null;pan=null;pinch=pinchInfo();return;}
  if(e.button===1||spaceDown){pan={x:e.clientX,y:e.clientY};cv.style.cursor='grabbing';e.preventDefault();return;}
  var p=pick(e),lh=hitLabel(e);
  tap={x:e.clientX,y:e.clientY,moved:false,shift:e.shiftKey||e.ctrlKey||e.metaKey,kind:'empty'};
  if(lh&&!ptMode&&(!p||p.d>10/view.f)){
    drag={kind:'lbl',id:lh,off0:Object.assign({dx:0,dy:0},labelOff[lh]),l0:toLayout(e),started:false};
    tap.kind='lbl';e.preventDefault();return;
  }
  if(p){drag={kind:'pt',bi:p.bi,name:p.name,lay0:lay,started:false};tap.kind='pt';e.preventDefault();return;}
  if(ptMode){placePoint(e);tap=null;e.preventDefault();return;}
  var s=hitSide(e);
  if(s&&!e.shiftKey){tap.kind='side';tap.side=s;startMoveCand(e,s.bi);e.preventDefault();return;}
  var pb=hitPoly(e);
  if(pb>=0&&!e.shiftKey){tap.kind='poly';startMoveCand(e,pb);e.preventDefault();return;}
  var l=toLayout(e);
  marq={x0:l[0],y0:l[1],x1:l[0],y1:l[1],on:false};
  e.preventDefault();
});
cv.addEventListener('pointermove',function(e){
  if(pts.has(e.pointerId))pts.set(e.pointerId,{x:e.clientX,y:e.clientY});
  if(pinch&&pts.size===2){
    var n=pinchInfo();
    zoomAt(n.mx,n.my,n.d/pinch.d);
    zoom.px+=n.mx-pinch.mx;zoom.py+=n.my-pinch.my;
    pinch=n;paint();return;
  }
  if(pan){
    zoom.px+=e.clientX-pan.x;zoom.py+=e.clientY-pan.y;
    pan={x:e.clientX,y:e.clientY};paint();return;
  }
  if(tap&&!tap.moved&&Math.hypot(e.clientX-tap.x,e.clientY-tap.y)>4)tap.moved=true;
  if(drag){
    if(!tap||!tap.moved)return;
    if(!drag.started){drag.started=true;if(drag.kind==='pt')ensureHints();cv.style.cursor='grabbing';}
    if(drag.kind==='pt')dragTo(e,true);
    else if(drag.kind==='lbl')moveLbl(e);
    else moveFig(e);
    return;
  }
  if(marq&&tap&&tap.moved){
    var l=toLayout(e);marq.x1=l[0];marq.y1=l[1];marq.on=true;paint();return;
  }
  if(spaceDown){cv.style.cursor='grab';return;}
  var pp=pick(e);
  cv.style.cursor=pp?'grab':(ptMode?'crosshair':((hitLabel(e)||hitSide(e)||hitPoly(e)>=0)?'move':'default'));
});
function endPointer(e){
  pts.delete(e.pointerId);
  if(pinch){if(pts.size<2){pinch=null;tap=null;drag=null;marq=null;}return;}
  if(pan){pan=null;cv.style.cursor=spaceDown?'grab':'default';return;}
  var add=tap&&tap.shift;
  if(drag){
    var d=drag;drag=null;
    if(d.started){
      if(d.kind==='pt'){drag=d;dragTo(e,false);drag=null;}
      else if(d.kind==='mv'){lay=layout(res);paint();}
      snap();
    }else if(d.kind==='pt')selectPoint(d.name,add);
    else if(d.kind==='mv'&&tap&&tap.side)choose({t:'len',pts:tap.side.pts},add);
    tap=null;cv.style.cursor='default';return;
  }
  if(marq){
    var m=marq;marq=null;
    if(m.on)selectRect(m,add);
    else if(!add&&!eqMode){S=[];renderSel();paint();}
    tap=null;paint();return;
  }
  tap=null;
}
cv.addEventListener('pointerup',endPointer);
cv.addEventListener('pointercancel',function(e){pts.delete(e.pointerId);drag=null;tap=null;marq=null;pan=null;pinch=null;update();});
cv.addEventListener('wheel',function(e){
  e.preventDefault();
  var r=cv.getBoundingClientRect();
  zoomAt(e.clientX-r.left,e.clientY-r.top,Math.exp(-e.deltaY*(e.deltaMode===1?0.05:0.0015)));
},{passive:false});
cv.addEventListener('contextmenu',function(e){e.preventDefault();});
$('zIn').onclick=function(){zoomBy(1.25);};
$('zOut').onclick=function(){zoomBy(0.8);};
$('zFit').onclick=zoomFit;
$('ptTool').onclick=function(){
  ptMode=!ptMode;this.classList.toggle('primary',ptMode);
  this.textContent=ptMode?'Кликни по рисунку…':'Ставить точки кликом';
  cv.style.cursor=ptMode?'crosshair':'default';
};

/* ---------- история и автосохранение ---------- */
function persist(){
  try{localStorage.setItem(LS,JSON.stringify({text:ta.value,hints:hints,styles:styles,boxPos:boxPos,labelOff:labelOff,opts:O()}));}catch(e){}
}
function state(){return JSON.stringify({t:ta.value,h:hints,s:styles,b:boxPos,l:labelOff});}
function snap(){
  persist();
  var s=state();if(hist[hi]===s)return;
  hist=hist.slice(0,hi+1);hist.push(s);
  if(hist.length>200)hist.shift();
  hi=hist.length-1;
}
function restore(i){
  if(i<0||i>=hist.length)return;
  hi=i;var d=JSON.parse(hist[i]);ta.value=d.t;hints=d.h;styles=d.s||{};boxPos=d.b||{};labelOff=d.l||{};update();persist();
}
function undo(){clearTimeout(snapTimer);snap();restore(hi-1);}
function redo(){restore(hi+1);}
$('undo').onclick=undo;$('redo').onclick=redo;

function saveFile(){
  var d={format:'mathdraw-geo',v:4,text:ta.value,hints:hints,styles:styles,boxPos:boxPos,labelOff:labelOff,opts:O()};
  var blob=new Blob([JSON.stringify(d)],{type:'application/json'});
  var a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download='figure.mathdraw.json';
  document.body.appendChild(a);a.click();a.remove();setTimeout(function(){URL.revokeObjectURL(a.href)},2000);
}
function makePng(cb){
  if(!lay)return;
  var k=Math.max(2,Math.ceil(1600/lay.W)),c=document.createElement('canvas');
  c.width=Math.round(lay.W*k);c.height=Math.round(lay.H*k);
  var g=c.getContext('2d');
  if($('bg').value==='white'){g.fillStyle='#fff';g.fillRect(0,0,c.width,c.height);}
  g.scale(k,k);drawAll(g,O());
  c.toBlob(cb,'image/png');
}
function downloadPng(){
  makePng(function(blob){
    var a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download='geometry.png';
    document.body.appendChild(a);a.click();a.remove();setTimeout(function(){URL.revokeObjectURL(a.href)},2000);
  });
}
$('save').onclick=saveFile;
$('png').onclick=downloadPng;
$('copyPng').onclick=function(){
  makePng(function(blob){
    try{
      navigator.clipboard.write([new ClipboardItem({'image/png':blob})]).then(
        function(){st.textContent='PNG скопирован в буфер обмена';},
        function(){st.textContent='Браузер не разрешил копирование картинки';});
    }catch(err){st.textContent='Копирование PNG в этом браузере недоступно';}
  });
};
$('loadBtn').onclick=function(){$('loadFile').click();};
$('loadFile').onchange=function(){
  var f=this.files[0];if(!f)return;
  var rd=new FileReader();
  rd.onload=function(){
    try{
      var d=JSON.parse(rd.result);
      if(d.format!=='mathdraw-geo')throw new Error('это не файл MathDraw');
      ta.value=d.text||'';hints=d.hints||null;styles=d.styles||{};boxPos=d.boxPos||{};labelOff=d.labelOff||{};S=[];eqMode=null;
      if(d.opts)applyOpts(d.opts);
      update();snap();
    }catch(err){st.textContent='Не удалось открыть файл: '+err.message;}
  };
  rd.readAsText(f);this.value='';
};
$('newBtn').onclick=function(){
  if(!confirm('Начать новый рисунок? Текущий будет очищен (можно вернуть кнопкой «Отмена»).'))return;
  ta.value='';hints=null;styles={};boxPos={};labelOff={};S=[];eqMode=null;zoomFit();update();snap();
};
$('resetPos').onclick=function(){hints=null;boxPos={};labelOff={};zoom={z:1,px:0,py:0};update();snap();};

/* ---------- клавиши ---------- */
document.addEventListener('keydown',function(e){
  var ae=document.activeElement,tag=ae?ae.tagName:'',inTa=(ae===ta);
  var inInput=(tag==='INPUT'&&ae.type!=='checkbox'&&ae.type!=='color')||tag==='SELECT';
  var mod=e.ctrlKey||e.metaKey;
  if(mod&&!e.altKey){
    if(e.code==='KeyZ'){if(inInput)return;e.preventDefault();if(e.shiftKey)redo();else undo();return;}
    if(e.code==='KeyY'){if(inInput)return;e.preventDefault();redo();return;}
    if(e.code==='KeyS'){e.preventDefault();saveFile();return;}
    if(e.code==='KeyE'){e.preventDefault();downloadPng();return;}
    if(inTa||inInput)return;
    if(e.code==='KeyA'){e.preventDefault();selectAll();return;}
    if(e.code==='KeyC'){if(copySel())e.preventDefault();return;}
    if(e.code==='KeyX'){if(copySel()){e.preventDefault();deleteSel();}return;}
    if(e.code==='KeyV'){e.preventDefault();doPaste();return;}
    if(e.code==='KeyD'){e.preventDefault();if(copySel())pasteText(clip);return;}
    return;
  }
  if(inTa||inInput)return;
  if(e.key==='Escape'){eqMode=null;S=[];renderSel();paint();}
  else if(e.key==='Delete'||e.key==='Backspace'){e.preventDefault();deleteSel();}
  else if(e.code==='Space'){spaceDown=true;cv.style.cursor='grab';e.preventDefault();}
  else if(e.key==='+'||e.key==='='){zoomBy(1.25);}
  else if(e.key==='-'){zoomBy(0.8);}
  else if(e.key==='0'){zoomFit();}
});
document.addEventListener('keyup',function(e){if(e.code==='Space'){spaceDown=false;cv.style.cursor='default';}});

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
 ['Окружность (без точек)','@circle'],
 ['Точка','{0}']
];
function nextCircleId(){
  var used={},j=1;
  (ta.value.match(/окр\s*\d+/gi)||[]).forEach(function(x){used[parseInt(x.replace(/\D/g,''),10)]=1;});
  (ta.value.match(/окр\s*[A-Z]{2}/gi)||[]).forEach(function(){var k=1;while(used[k])k++;used[k]=1;});
  while(used[j])j++;
  return j;
}
TPL.forEach(function(t){
  var b=document.createElement('button');b.className='mini';b.textContent=t[0];
  b.onclick=function(){
    var txt;
    if(t[1]==='@circle'){var n=nextCircleId();txt='окр'+n;}
    else{var L=freeLetters(4);txt=t[1].replace(/\{(\d)\}/g,function(m,i){return L[i]});}
    var base=ta.value.replace(/\s+$/,'');
    ta.value=(base?base+'\n\n':'')+txt;
    update();snap();ta.scrollTop=ta.scrollHeight;
  };
  $('figs').appendChild(b);
});

Array.prototype.forEach.call(document.querySelectorAll('.opt'),function(e){
  e.addEventListener('input',function(){paint();persist();});
  e.addEventListener('change',function(){paint();persist();});
});
$('oScale').addEventListener('change',function(){if(res){lay=layout(res);paint();}persist();});
new ResizeObserver(paint).observe(cv);

(function loadSaved(){
  try{
    var d=JSON.parse(localStorage.getItem(LS)||'null');
    if(d&&typeof d.text==='string'){
      ta.value=d.text;hints=d.hints||null;styles=d.styles||{};boxPos=d.boxPos||{};labelOff=d.labelOff||{};
      if(d.opts)applyOpts(d.opts);
    }else ta.value=DEFAULT;
  }catch(e){ta.value=DEFAULT;}
})();
update();snap();
})();
