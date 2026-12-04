/* Ядро: разбор условий + решатель (метод Левенберга-Марквардта) */
(function(){
'use strict';
var UN={'':1,'см':1,cm:1,'мм':.1,mm:.1,'дм':10,dm:10,'м':100,m:100,'км':1e5,km:1e5};
var FLIP={'<':'>','>':'<'};

function term(t){
  var m=/^(\d*\.?\d+)([a-zа-я]*)$/.exec(t);
  if(m){
    if(!(m[2] in UN))throw new Error('неизвестная единица «'+m[2]+'»');
    return{t:'num',v:parseFloat(m[1]),u:m[2],raw:t};
  }
  m=/^(?:(\d*\.?\d+)\*?)?(∠|угл|угол|уг|angle)?([A-Z]{2,3})(?:([*\/])(\d*\.?\d+))?$/.exec(t);
  if(!m)throw new Error('не понял «'+t+'»');
  var pts=m[3].split(''),k=m[1]?parseFloat(m[1]):1;
  if(m[5])k=m[4]==='*'?k*parseFloat(m[5]):k/parseFloat(m[5]);
  if(m[2]){
    if(pts.length!==3)throw new Error('угол — это три буквы, например угл ABC (B — вершина)');
    return{t:'ang',pts:pts,k:k};
  }
  if(pts.length===3)throw new Error(m[3]+' — это что? Треугольник: «тр '+m[3]+'», угол: «угл '+m[3]+'»');
  return{t:'len',pts:pts,k:k};
}

function mk(L,op,R,src){
  if(op==='<=')op='<';if(op==='>=')op='>';
  if(L.t==='num'&&R.t==='num')throw new Error('сравниваются два числа');
  if(L.t==='num'){var tmp=L;L=R;R=tmp;op=FLIP[op]||op;}
  if(R.t==='num'){
    var v=R.v,label=R.raw;
    if(L.t==='len')v*=UN[R.u];else{v=v*Math.PI/180;label=R.v+'°';}
    return{t:L.t,a:L,b:{v:v},op:op,label:L.k===1?label:null,src:src};
  }
  if(L.t!==R.t)throw new Error('нельзя сравнивать длину с углом');
  return{t:L.t,a:L,b:R,op:op,src:src};
}

function parse(text){
  var out={polys:[],segs:[],cons:[],pts:[],links:[],errors:[]},seen={},last=null;
  function addP(a){a.forEach(function(c){if(!seen[c]){seen[c]=1;out.pts.push(c)}})}
  function addSeg(p,cur){
    var k=p.slice().sort().join('');
    if(out.segs.some(function(s){return s.slice().sort().join('')===k}))return;
    var sg=[p[0],p[1]];out.segs.push(sg);cur.segs.push(sg);
  }
  text=text.replace(/(\d),(\d)/g,'$1.$2');
  text.split(/[\n;,]+/).forEach(function(raw0){
    var raw=raw0,hid=false,mh=/(?:^|\s)(скр|скрыть|невид|invis|hide)\s*$/i.exec(raw);
    if(mh){hid=true;raw=raw.slice(0,mh.index);}
    var s=raw.replace(/\s+/g,'').replace(/≤/g,'<=').replace(/≥/g,'>=').replace(/°|град/g,'');
    if(!s){
      if(hid&&last){
        last.cons.forEach(function(c){c.hidden=true});
        last.segs.forEach(function(sg){var i=out.segs.indexOf(sg);if(i>=0)out.segs.splice(i,1)});
      }
      return;
    }
    var cur={cons:[],segs:[]};last=cur;
    try{
      var m=/^(?:тр|tri|△|чт|quad|poly|мн|фиг)([A-Za-z]{3,})(почасовой|час)?$/i.exec(s);
      if(m){var p=m[1].toUpperCase().split('');if(m[2])p.cw=true;out.polys.push(p);addP(p);return;}
      m=/^(?:отр|seg)([A-Za-z]{2})$/i.exec(s);
      if(m){var q=m[1].toUpperCase().split('');addP(q);if(!hid)addSeg(q,cur);return;}
      m=/^([A-Z])(?:~|рядом)([A-Z])$/.exec(s);
      if(m){addP([m[1],m[2]]);out.links.push([m[1],m[2]]);return;}
      if(/^[A-Z]{2}$/.test(s)){var q2=s.split('');addP(q2);if(!hid)addSeg(q2,cur);return;}
      if(/^[A-Z]+$/.test(s)){addP(s.split(''));return;}
      var list=[];
      if(s.indexOf(':')>=0){
        m=/^(.+)=([\d.]+(?::[\d.]+)+)$/.exec(s);
        if(!m)throw new Error('отношение пишется так: AB:BC=2:3');
        var ts=m[1].split(':').map(term),as=m[2].split(':').map(parseFloat);
        if(ts.length!==as.length)throw new Error('в отношении должно быть поровну частей');
        for(var i=0;i<ts.length-1;i++){
          if(ts[i].t==='num'||ts[i].t!==ts[i+1].t)throw new Error('в отношении сравниваются величины одного вида');
          var A=Object.assign({},ts[i]),B=Object.assign({},ts[i+1]);
          A.k*=as[i+1];B.k*=as[i];
          list.push({t:A.t,a:A,b:B,op:'=',src:raw.trim()});
        }
      }else{
        var tk=s.split(/(<=|>=|=|<|>)/);
        if(tk.length<3)throw new Error('не понял');
        for(var j=0;j+2<tk.length;j+=2)list.push(mk(term(tk[j]),tk[j+1],term(tk[j+2]),raw.trim()));
      }
      list.forEach(function(c){
        addP(c.a.pts);if(c.b.pts)addP(c.b.pts);
        out.cons.push(c);cur.cons.push(c);
        if(hid)c.hidden=true;
        else if(c.op==='='&&c.t==='len'){addSeg(c.a.pts,cur);if(c.b.pts)addSeg(c.b.pts,cur);}
      });
    }catch(e){out.errors.push(raw.trim()+' → '+e.message);}
  });
  out.polys=out.polys.filter(function(p){
    if(p.length>=3)return true;out.errors.push('многоугольник: нужно минимум 3 точки');return false;
  });
  return out;
}

function qv(t,o,P){
  var a=P[o.pts[0]],b=P[o.pts[1]];
  if(t==='len')return o.k*Math.hypot(a[0]-b[0],a[1]-b[1]);
  var c=P[o.pts[2]],ux=a[0]-b[0],uy=a[1]-b[1],vx=c[0]-b[0],vy=c[1]-b[1];
  return o.k*Math.atan2(Math.abs(ux*vy-uy*vx),ux*vx+uy*vy);
}
function cres(c,P,L){
  var l=qv(c.t,c.a,P),r=c.b.v!==undefined?c.b.v:qv(c.t,c.b,P);
  var d=l-r,m=0.05*(Math.abs(l)+Math.abs(r))+1e-6;
  if(c.op==='<')d=Math.max(0,d+m);else if(c.op==='>')d=Math.max(0,-d+m);
  return c.t==='ang'?d*L:d;
}
/* обычные условия дают одну невязку, построения (c.fn) — массив */
function resv(c,P,L){return c.fn?c.fn(P,L):[cres(c,P,L)];}

function lin(A,b,n){
  var i,r,c,p,t,f;
  for(i=0;i<n;i++){
    p=i;for(r=i+1;r<n;r++)if(Math.abs(A[r][i])>Math.abs(A[p][i]))p=r;
    t=A[i];A[i]=A[p];A[p]=t;t=b[i];b[i]=b[p];b[p]=t;
    if(Math.abs(A[i][i])<1e-18)return null;
    for(r=i+1;r<n;r++){f=A[r][i]/A[i][i];if(f){for(c=i;c<n;c++)A[r][c]-=f*A[i][c];b[r]-=f*b[i];}}
  }
  var x=new Array(n);
  for(i=n-1;i>=0;i--){t=b[i];for(c=i+1;c<n;c++)t-=A[i][c]*x[c];x[i]=t/A[i][i];}
  return x;
}
function sq(r){var s=0;for(var i=0;i<r.length;i++)s+=r[i]*r[i];return s;}

function lm(x,res,iters){
  var N=x.length,r=res(x),f=sq(r),lam=1e-2,it,j,a,b;
  for(it=0;it<iters&&f>1e-22;it++){
    var cols=[];
    for(j=0;j<N;j++){
      var h=1e-6*(1+Math.abs(x[j])),old=x[j];x[j]=old+h;var r2=res(x);x[j]=old;
      var col=new Array(r.length);for(a=0;a<r.length;a++)col[a]=(r2[a]-r[a])/h;cols.push(col);
    }
    var JTJ=[],g=[];
    for(a=0;a<N;a++){
      JTJ.push(new Array(N));var s=0;
      for(b=0;b<N;b++){var d=0;for(var k=0;k<r.length;k++)d+=cols[a][k]*cols[b][k];JTJ[a][b]=d;}
      for(k=0;k<r.length;k++)s+=cols[a][k]*r[k];g.push(s);
    }
    var ok=false;
    for(var tr=0;tr<25;tr++){
      var M=JTJ.map(function(row,i){var c=row.slice();c[i]+=lam*(row[i]+1e-9);return c;});
      var d2=lin(M,g.map(function(v){return -v}),N);
      if(d2){
        var xn=x.map(function(v,i){return v+d2[i]}),rn=res(xn),fn=sq(rn);
        if(fn<f){x=xn;r=rn;f=fn;lam=Math.max(lam/3,1e-12);ok=true;break;}
      }
      lam*=4;
    }
    if(!ok)break;
  }
  return x;
}

/* расположение после решения: равнобедренный — основание горизонтально, вершина вверху;
   прямоугольный — прямой угол внизу слева; остальные — первая сторона внизу.
   Обход точек: по умолчанию против часовой, с «час» — по часовой (A слева внизу, B вверху, C справа внизу). */
function orient(P,names,pl){
  var base=null,third=null,cw=!!(pl&&pl.cw);
  function d(a,b){return Math.hypot(P[a][0]-P[b][0],P[a][1]-P[b][1]);}
  function dot(v,p,q){return(P[p][0]-P[v][0])*(P[q][0]-P[v][0])+(P[p][1]-P[v][1])*(P[q][1]-P[v][1]);}
  if(pl&&pl.length===3){
    var a=pl[0],b=pl[1],c=pl[2],ab=d(a,b),bc=d(b,c),ca=d(c,a),m=Math.max(ab,bc,ca)||1,tol=1e-5*m;
    var e1=Math.abs(ab-bc)<tol,e2=Math.abs(bc-ca)<tol,e3=Math.abs(ca-ab)<tol;
    if(e1&&e2)base=[a,b,c];
    else if(e1)base=[a,c,b];
    else if(e2)base=[b,a,c];
    else if(e3)base=[b,c,a];
    else{
      var found=null;
      [[a,b,c],[b,c,a],[c,a,b]].forEach(function(t){if(!found&&Math.abs(dot(t[0],t[1],t[2]))<1e-5*m*m)found=t;});
      if(found)base=d(found[0],found[1])>=d(found[0],found[2])?[found[0],found[1],found[2]]:[found[0],found[2],found[1]];
    }
    if(!base)base=cw?[a,c,b]:[a,b,c];
  }else if(pl)base=cw?[pl[0],pl[pl.length-1],null]:[pl[0],pl[1],null];
  else base=[names[0],names[1],null];
  third=base[2];
  var o=P[base[0]],e=P[base[1]],ang=Math.atan2(e[1]-o[1],e[0]-o[0]),cs=Math.cos(-ang),sn=Math.sin(-ang);
  names.forEach(function(s){var dx=P[s][0]-o[0],dy=P[s][1]-o[1];P[s]=[dx*cs-dy*sn,dx*sn+dy*cs];});
  var flip=false;
  if(third)flip=P[third][1]<0;
  else if(pl){
    var cyy=0;pl.forEach(function(s){cyy+=P[s][1]});
    flip=cyy<0;
  }
  if(flip)names.forEach(function(s){P[s][1]=-P[s][1]});
  if(pl){
    var area=0;
    for(var q=0;q<pl.length;q++){var u=P[pl[q]],w=P[pl[(q+1)%pl.length]];area+=u[0]*w[1]-w[0]*u[1];}
    var ok=cw?area<0:area>0;
    if(!ok&&Math.abs(area)>1e-12)names.forEach(function(s){P[s][0]=-P[s][0]});
  }
}

/* opt: hints {имя:[x,y]} — стартовое положение, pin {имя:[x,y]} — тянем точку, fast — быстрый режим для перетаскивания */
function solveComp(comp,opt){
  opt=opt||{};
  var names=comp.names,n=names.length,hint=opt.hints,pin=opt.pin||{};
  var full=!!hint&&names.every(function(s){return hint[s]});
  var lens=[];
  comp.cons.forEach(function(c){if(c.t==='len'&&c.b.v&&c.a.k>0)lens.push(c.b.v/c.a.k)});
  var L=lens.length?lens.reduce(function(a,b){return a+b})/lens.length:5;
  if(!(L>0))L=5;
  function toP(x){var P={};names.forEach(function(s,i){P[s]=[x[2*i],x[2*i+1]]});return P;}
  function consRes(x){
    var P=toP(x),out=[];
    comp.cons.forEach(function(c){resv(c,P,L).forEach(function(v){out.push(v)})});
    return out;
  }
  /* «мягкие» пожелания (например, точка на отрезке по умолчанию посередине): только в первой фазе, не входят в оценку */
  function softRes(x){
    var P=toP(x),out=[];
    comp.cons.forEach(function(c){if(c.soft)c.soft(P,L).forEach(function(v){out.push(v)})});
    return out;
  }
  function pinRes(x){
    var r=[];
    names.forEach(function(s,i){var p=pin[s];if(p)r.push(0.3*(x[2*i]-p[0]),0.3*(x[2*i+1]-p[1]));});
    return r;
  }
  var best=null,seed=7,tries=opt.fast?1:8;
  function rnd(){seed=(seed*1103515245+12345)&0x7fffffff;return seed/0x7fffffff;}
  for(var t=0;t<tries;t++){
    var x0=[],hinted=(t===0&&full);
    for(var i=0;i<n;i++){
      if(hinted){x0.push(hint[names[i]][0],hint[names[i]][1]);continue;}
      var ang=2*Math.PI*i/n+(t?rnd()*2:0.4),rad=L*(t?0.4+rnd()*1.2:1);
      x0.push(rad*Math.cos(ang),rad*Math.sin(ang));
    }
    var xs=lm(x0.slice(),function(x){
      var r=consRes(x).concat(pinRes(x));
      if(!hinted)r=r.concat(softRes(x));
      for(var k=0;k<x.length;k++)r.push(0.01*(x[k]-x0[k]));
      return r;
    },opt.fast?80:120);
    xs=lm(xs,function(x){return consRes(x).concat(pinRes(x))},opt.fast?120:200);
    var cost=sq(consRes(xs));
    if(!best||cost<best.cost)best={x:xs,cost:cost,t:t};
    if(cost<1e-10*L*L)break;
  }
  var P=toP(best.x),bad=[];
  comp.cons.forEach(function(c){
    var worst=0;resv(c,P,L).forEach(function(v){worst=Math.max(worst,Math.abs(v))});
    if(worst>1e-4*L&&bad.indexOf(c.src)<0)bad.push(c.src);
  });
  if(n>=2&&!(full&&best.t===0))orient(P,names,comp.polys.length?comp.polys[0]:null);
  comp.pts=P;comp.bad=bad;comp.ok=!bad.length;
  return comp;
}

/* extra от модуля построений: points, cons, segs, circles, marks, alts, pars */
function build(text,extra,opt){
  extra=extra||{};
  var p=parse(text),par={};
  (extra.points||[]).forEach(function(a){if(p.pts.indexOf(a)<0)p.pts.push(a)});
  (extra.cons||[]).forEach(function(c){p.cons.push(c)});
  (extra.segs||[]).forEach(function(s){p.segs.push(s);s.forEach(function(a){if(p.pts.indexOf(a)<0)p.pts.push(a)})});
  function f(a){while(par[a]!==a){par[a]=par[par[a]];a=par[a];}return a;}
  function un(arr){for(var i=1;i<arr.length;i++)par[f(arr[i])]=f(arr[0]);}
  function cp(c){return c.fn?c.pts:c.a.pts.concat(c.b.pts||[]);}
  p.pts.forEach(function(a){par[a]=a});
  p.polys.forEach(un);p.segs.forEach(un);p.links.forEach(un);
  p.cons.forEach(function(c){cp(c).forEach(function(a){if(par[a]===undefined)par[a]=a});un(cp(c))});
  var comps=[],map={};
  p.pts.forEach(function(a){
    var r=f(a);
    if(!map[r]){map[r]={names:[],polys:[],segs:[],cons:[],circles:[],marks:[],alts:[],pars:[]};comps.push(map[r]);}
    map[r].names.push(a);
  });
  p.polys.forEach(function(x){map[f(x[0])].polys.push(x)});
  p.segs.forEach(function(x){map[f(x[0])].segs.push(x)});
  p.cons.forEach(function(c){map[f(cp(c)[0])].cons.push(c)});
  (extra.circles||[]).forEach(function(c){if(par[c.c]!==undefined)map[f(c.c)].circles.push(c)});
  (extra.marks||[]).forEach(function(c){if(par[c.at]!==undefined)map[f(c.at)].marks.push(c)});
  (extra.alts||[]).forEach(function(c){if(par[c.D]!==undefined)map[f(c.D)].alts.push(c)});
  (extra.pars||[]).forEach(function(c){if(par[c.a[0]]!==undefined)map[f(c.a[0])].pars.push(c)});
  comps.forEach(function(c){solveComp(c,opt)});
  return{comps:comps,errors:p.errors};
}
window.GEO={build:build};
})();
