/* Отрисовка и интерфейс геометрии */
(function(){
'use strict';
var ta=document.getElementById('src'),cv=document.getElementById('cv'),st=document.getElementById('status');
var ctx=cv.getContext('2d'),res=null,lay=null,timer=0;
var M=70,S=480,INK='#1f2430';
ta.value='тр ABC\nAB=6см, BC=8см, AC=5см\n\nтр DEF\nDE=EF\n∠DEF=90';

function layout(r){
  var boxes=[],k=r.comps.length;
  r.comps.forEach(function(c){
    var xs=[],ys=[];
    c.names.forEach(function(s){xs.push(c.pts[s][0]);ys.push(c.pts[s][1])});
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

function drawBox(g,b){
  var c=b.c;
  function sp(s){var p=c.pts[s];return[b.x+M+(p[0]-b.minx)*b.u,b.y+M+(b.maxy-p[1])*b.u];}
  var sx=0,sy=0;
  c.names.forEach(function(s){var p=sp(s);sx+=p[0];sy+=p[1];});
  var cx=sx/c.names.length,cy=sy/c.names.length,edges={};
  function edge(a,z){edges[[a,z].sort().join('')]=1;g.moveTo.apply(g,sp(a));g.lineTo.apply(g,sp(z));}

  g.lineJoin='round';g.lineCap='round';
  c.polys.forEach(function(pl){
    g.beginPath();pl.forEach(function(s,i){var p=sp(s);if(i)g.lineTo(p[0],p[1]);else g.moveTo(p[0],p[1]);});
    g.closePath();g.fillStyle='rgba(37,99,235,.07)';g.fill();
    g.strokeStyle=INK;g.lineWidth=3;g.stroke();
    pl.forEach(function(s,i){edges[[s,pl[(i+1)%pl.length]].sort().join('')]=1;});
  });
  c.segs.forEach(function(sg){g.beginPath();edge(sg[0],sg[1]);g.strokeStyle=INK;g.lineWidth=3;g.stroke();});

  c.cons.forEach(function(k){
    if(k.b.v===undefined||!k.label||k.op!=='=')return;
    if(k.t==='len'){
      var p=sp(k.a.pts[0]),q=sp(k.a.pts[1]),mx=(p[0]+q[0])/2,my=(p[1]+q[1])/2,dx=q[0]-p[0],dy=q[1]-p[1],l=Math.hypot(dx,dy)||1;
      var nx=-dy/l,ny=dx/l;
      if(nx*(mx-cx)+ny*(my-cy)<0){nx=-nx;ny=-ny;}
      if(!edges[k.a.pts.slice().sort().join('')]){
        g.beginPath();g.setLineDash([6,5]);g.moveTo(p[0],p[1]);g.lineTo(q[0],q[1]);
        g.strokeStyle='#6b7385';g.lineWidth=1.5;g.stroke();g.setLineDash([]);
      }
      halo(g,k.label,mx+nx*17,my+ny*17,'600 16px system-ui,sans-serif','#b45309');
    }else{
      var A=sp(k.a.pts[0]),B=sp(k.a.pts[1]),C=sp(k.a.pts[2]);
      var a1=Math.atan2(A[1]-B[1],A[0]-B[0]),a2=Math.atan2(C[1]-B[1],C[0]-B[0]),df=a2-a1;
      while(df>Math.PI)df-=2*Math.PI;while(df<-Math.PI)df+=2*Math.PI;
      var r=Math.min(32,0.4*Math.min(Math.hypot(A[0]-B[0],A[1]-B[1]),Math.hypot(C[0]-B[0],C[1]-B[1])));
      g.beginPath();g.strokeStyle='#b45309';g.lineWidth=2;
      if(Math.abs(Math.abs(df)-Math.PI/2)<1e-4){
        var ux=Math.cos(a1)*r*.7,uy=Math.sin(a1)*r*.7,vx=Math.cos(a2)*r*.7,vy=Math.sin(a2)*r*.7;
        g.moveTo(B[0]+ux,B[1]+uy);g.lineTo(B[0]+ux+vx,B[1]+uy+vy);g.lineTo(B[0]+vx,B[1]+vy);
      }else g.arc(B[0],B[1],r,a1,a2,df<0);
      g.stroke();
      var am=a1+df/2;
      halo(g,k.label,B[0]+Math.cos(am)*(r+16),B[1]+Math.sin(am)*(r+16),'600 15px system-ui,sans-serif','#b45309');
    }
  });

  c.names.forEach(function(s){
    var p=sp(s),dx=p[0]-cx,dy=p[1]-cy,l=Math.hypot(dx,dy);
    if(l<1e-6){dx=1;dy=-1;l=Math.SQRT2;}
    g.beginPath();g.arc(p[0],p[1],4,0,2*Math.PI);g.fillStyle=INK;g.fill();
    halo(g,s,p[0]+dx/l*19,p[1]+dy/l*19,'italic 600 22px "Times New Roman",serif',INK);
  });
}

function drawAll(g){lay.boxes.forEach(function(b){drawBox(g,b)});}

function update(){
  res=GEO.build(ta.value);lay=layout(res);
  var msg=res.errors.slice();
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
  drawAll(ctx);
}
ta.addEventListener('input',function(){clearTimeout(timer);timer=setTimeout(update,120);});
new ResizeObserver(paint).observe(cv);

document.getElementById('png').onclick=function(){
  if(!lay)return;
  var k=Math.max(2,Math.ceil(1600/lay.W)),c=document.createElement('canvas');
  c.width=Math.round(lay.W*k);c.height=Math.round(lay.H*k);
  var g=c.getContext('2d');
  if(document.getElementById('bg').value==='white'){g.fillStyle='#fff';g.fillRect(0,0,c.width,c.height);}
  g.scale(k,k);drawAll(g);
  c.toBlob(function(blob){
    var a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download='geometry.png';
    document.body.appendChild(a);a.click();a.remove();setTimeout(function(){URL.revokeObjectURL(a.href)},2000);
  },'image/png');
};
update();
})();
