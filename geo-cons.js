/* Построения: середина, биссектриса, медиана, высота, перпендикуляр, параллельность,
   пересечение, окружности (в том числе без имён точек: окр1, окр2…), касательные,
   отношения «точка на окружности», «центр», «диаметр», «хорда», «радиус», касание окружностей.
   Строки превращаются в условия для решателя. */
(function(){
'use strict';
var UN={'':1,'см':1,cm:1,'мм':.1,mm:.1,'дм':10,dm:10,'м':100,m:100,'км':1e5,km:1e5};
function sub(a,b){return[a[0]-b[0],a[1]-b[1]]}
function cr(u,v){return u[0]*v[1]-u[1]*v[0]}
function dt(u,v){return u[0]*v[0]+u[1]*v[1]}
function hy(u){return Math.hypot(u[0],u[1])||1e-9}
function onLine(P,q,a,b){var ab=sub(P[b],P[a]);return cr(sub(P[q],P[a]),ab)/hy(ab);}
function between(P,q,a,b){
  var ab=sub(P[b],P[a]),l=hy(ab),t=dt(sub(P[q],P[a]),ab)/(l*l);
  return t<0?-t*l:(t>1?(t-1)*l:0);
}
function eqLen(a,b,src){return{t:'len',a:{pts:a,k:1},b:{pts:b,k:1},op:'=',src:src};}
function eqAng(a,b,src){return{t:'ang',a:{pts:a,k:1},b:{pts:b,k:1},op:'=',src:src};}
function fn(pts,f,src){return{t:'fn',op:'fn',pts:pts,fn:f,src:src};}
/* точка на отрезке; «мягко» предпочитает середину, чтобы не слипаться с концом */
function onSeg(q,a,b,src){
  var c=fn([q,a,b],function(P){return[onLine(P,q,a,b),between(P,q,a,b)]},src);
  c.soft=function(P){
    var ab=sub(P[b],P[a]),l=hy(ab),t=dt(sub(P[q],P[a]),ab)/(l*l);
    return[0.1*(t-0.5)*l];
  };
  return c;
}
function L2(s){return s.split('');}

function run(text){
  var ex={points:[],cons:[],segs:[],circles:[],marks:[],alts:[],pars:[]},errors=[],out=[];
  var circ={},tanN={};
  function pts(){for(var i=0;i<arguments.length;i++)L2(arguments[i]).forEach(function(c){if(ex.points.indexOf(c)<0)ex.points.push(c)});}
  function addPt(n){if(ex.points.indexOf(n)<0)ex.points.push(n);}
  /* окружность №n: внутренние точки _n (центр) и _nr (точка на окружности); радиус по умолчанию «мягкий» */
  function getCirc(id){
    if(!circ[id]){
      var o={id:id,c:'_'+id,through:'_'+id+'r',rl:null};
      circ[id]=o;addPt(o.c);addPt(o.through);ex.circles.push(o);
      var f=fn([o.c,o.through],function(){return[];},'окр'+id);
      f.soft=function(P,L){return[0.1*(hy(sub(P[o.c],P[o.through]))-L)];};
      ex.cons.push(f);
    }
    return circ[id];
  }
  function freeId(){var i=1;while(circ[i])i++;return i;}
  function same(a,b,src){return fn([a,b],function(P){return[P[a][0]-P[b][0],P[a][1]-P[b][1]];},src);}
  function radOf(o,P){return hy(sub(P[o.c],P[o.through]));}
  function onCircle(o,A,src){return fn([o.c,o.through,A],function(P){return[hy(sub(P[o.c],P[A]))-radOf(o,P)];},src);}
  text.split(/[\n;,]+/).forEach(function(raw){
    var s=raw.replace(/\s+/g,'').replace(/окружность/gi,'окр'),m,src=raw.trim();
    if(!s)return;
    try{
      // точка (или сразу несколько точек) на окружности: A∈окр1, ABC∈окр1, P∈окр1∩окр2
      if((m=/^([A-Z]+)(?:∈|на|in)(?:окр|circle)(\d+)(?:(?:∩|и|and)(?:окр|circle)(\d+))?$/.exec(s))){
        var lets=m[1].split(''),oa=getCirc(parseInt(m[2],10)),ob=m[3]?getCirc(parseInt(m[3],10)):null;
        pts(m[1]);
        lets.forEach(function(Lt){ex.cons.push(onCircle(oa,Lt,src));if(ob)ex.cons.push(onCircle(ob,Lt,src));});
        return;
      }
      // центр: O - центр окр1, O=центр окр1, центр окр1 O
      if((m=/^([A-Z])[-–—=:]?(?:центр|center)(?:окр|circle)(\d+)$/.exec(s))){
        pts(m[1]);ex.cons.push(same(getCirc(parseInt(m[2],10)).c,m[1],src));return;
      }
      if((m=/^(?:центр|center)(?:окр|circle)(\d+)[-–—=:]?([A-Z])$/.exec(s))){
        pts(m[2]);ex.cons.push(same(getCirc(parseInt(m[1],10)).c,m[2],src));return;
      }
      // точки пересечения двух окружностей: P=окр1∩окр2, PQ=окр1∩окр2 (две точки по разные стороны)
      if((m=/^([A-Z]+)=(?:окр|circle)(\d+)(?:∩|пересек|inter)(?:окр|circle)(\d+)$/.exec(s))){
        var ic1=getCirc(parseInt(m[2],10)),ic2=getCirc(parseInt(m[3],10)),many=m[1].length>1;
        pts(m[1]);
        m[1].split('').forEach(function(Lt,i){
          var sg2=(i%2===0)?1:-1;
          ex.cons.push(onCircle(ic1,Lt,src),onCircle(ic2,Lt,src));
          if(many)ex.cons.push(fn([Lt,ic1.c,ic2.c,ic1.through],function(P){
            var C1=P[ic1.c],d=sub(P[ic2.c],C1),side=cr(sub(P[Lt],C1),d)/hy(d);
            return[Math.max(0,0.05*radOf(ic1,P)-sg2*side)];
          },src));
        });
        return;
      }
      // касание двух окружностей: окр1 касат окр2 (внешне), окр1 касат внутр окр2
      if((m=/^(?:окр|circle)(\d+)(?:касат|tan)(внутр|внеш)?(?:окр|circle)(\d+)$/.exec(s))){
        var t1=getCirc(parseInt(m[1],10)),t2=getCirc(parseInt(m[3],10)),inn=(m[2]==='внутр');
        ex.cons.push(fn([t1.c,t1.through,t2.c,t2.through],function(P){
          var d=hy(sub(P[t1.c],P[t2.c])),r1=radOf(t1,P),r2=radOf(t2,P);
          return[d-(inn?Math.abs(r1-r2):r1+r2)];
        },src));
        return;
      }
      // прямая касается окружности: AB касат окр1, AB касат окр1 в T
      if((m=/^([A-Z]{2})(?:касат|tan)(?:окр|circle)(\d+)(?:в([A-Z]))?$/.exec(s))){
        var la=m[1][0],lb=m[1][1],to=getCirc(parseInt(m[2],10)),tt=m[3]||null;
        pts(m[1]);ex.segs.push([la,lb]);
        if(tt){
          pts(tt);
          ex.cons.push(fn([la,lb,tt,to.c,to.through],function(P){
            var t=sub(P[tt],P[to.c]),ab=sub(P[lb],P[la]);
            return[onLine(P,tt,la,lb),hy(t)-radOf(to,P),dt(t,ab)/hy(ab)];
          },src));
          ex.segs.push([to.c,tt]);
          ex.marks.push({at:tt,a:to.c,b:la,c:lb});
        }else{
          ex.cons.push(fn([la,lb,to.c,to.through],function(P){return[Math.abs(onLine(P,to.c,la,lb))-radOf(to,P)];},src));
        }
        return;
      }
      // диаметр / хорда / радиус (отрезок): AB диаметр окр1, AB хорда окр1, OA радиус окр1
      if((m=/^([A-Z]{2})(диаметр|диам|diam|хорда|chord|радиус|рад|radius)(?:окр|circle)(\d+)$/.exec(s))){
        var sa=m[1][0],sb=m[1][1],kd=m[2],oo=getCirc(parseInt(m[3],10));
        pts(m[1]);ex.segs.push([sa,sb]);
        if(/^(диам|diam)/.test(kd)){
          ex.cons.push(onCircle(oo,sa,src),onCircle(oo,sb,src),fn([sa,sb,oo.c],function(P){
            return[P[oo.c][0]-(P[sa][0]+P[sb][0])/2,P[oo.c][1]-(P[sa][1]+P[sb][1])/2];
          },src));
        }else if(/^(хорда|chord)/.test(kd)){
          ex.cons.push(onCircle(oo,sa,src),onCircle(oo,sb,src));
        }else{
          ex.cons.push(same(oo.c,sa,src),same(oo.through,sb,src));
        }
        return;
      }
      // описанная / вписанная окружность с номером: окр1 опис ABC (любое число точек), окр1 впис ABC (треугольник)
      if((m=/^(?:окр|circle)(\d+)[=:]?(опис|впис|circ|inc)([A-Z]{3,})$/.exec(s))){
        var oc=getCirc(parseInt(m[1],10)),Lt3=m[3].split('');
        pts(m[3]);
        if(m[2]==='опис'||m[2]==='circ'){
          ex.cons.push(same(oc.through,Lt3[0],src));
          for(var q=1;q<Lt3.length;q++)ex.cons.push(onCircle(oc,Lt3[q],src));
        }else{
          if(Lt3.length!==3)throw new Error('вписанная окружность — для треугольника (три точки)');
          ex.cons.push(fn([oc.c,oc.through].concat(Lt3),function(P){
            var r=radOf(oc,P),res=[];
            for(var i=0;i<3;i++){
              var a=Lt3[i],b=Lt3[(i+1)%3],c=Lt3[(i+2)%3],sgn=onLine(P,c,a,b)<0?-1:1;
              res.push(sgn*onLine(P,oc.c,a,b)-r);
            }
            return res;
          },src));
        }
        return;
      }
      // окружность по номеру: окр1, окр1 центр O, окр1 через A, окр1 центр O через A, окр1 через ABC
      if((m=/^(?:окр|circle)(\d+)(.*)$/.exec(s))){
        var o1=getCirc(parseInt(m[1],10)),rest=m[2],mc,mt;
        if((mc=/^(?:центр|ц)([A-Z])/.exec(rest))){pts(mc[1]);ex.cons.push(same(o1.c,mc[1],src));rest=rest.slice(mc[0].length);}
        if((mt=/^(?:через|чер)([A-Z]{1,3})/.exec(rest))){
          var Ls=mt[1].split('');pts(mt[1]);ex.cons.push(same(o1.through,Ls[0],src));
          for(var i=1;i<Ls.length;i++)ex.cons.push(onCircle(o1,Ls[i],src));
          rest=rest.slice(mt[0].length);
        }
        if(rest)throw new Error('не понял «'+rest+'»');
        return;
      }
      // радиус / диаметр: R окр1 = 5см, d окр1 = 10, R окр1 = R окр2, R окр1 = AB
      if((m=/^(R|r|радиус|рад|d|диам)\(?(?:окр|circle)(\d+)\)?=(.+)$/.exec(s))){
        var isD=(m[1]==='d'||m[1]==='диам'),f=isD?0.5:1,o2=getCirc(parseInt(m[2],10)),rhs=m[3],nm=/^(\d*\.?\d+)([a-zа-я]*)$/.exec(rhs);
        if(nm){
          if(!(nm[2] in UN))throw new Error('неизвестная единица «'+nm[2]+'»');
          var v=parseFloat(nm[1])*UN[nm[2]]*f;
          ex.cons.push(fn([o2.c,o2.through],function(P){return[radOf(o2,P)-v];},src));
          o2.rl=(isD?'d=':'R=')+rhs;
          return;
        }
        var qm=/^(\d*\.?\d+)?\*?(?:(?:R|r)\(?(?:окр|circle)(\d+)\)?|([A-Z]{2}))$/.exec(rhs);
        if(!qm)throw new Error('после = нужно число (5см), радиус другой окружности или отрезок');
        var k=qm[1]?parseFloat(qm[1]):1;
        if(qm[2]){
          var o3=getCirc(parseInt(qm[2],10));
          ex.cons.push(fn([o2.c,o2.through,o3.c,o3.through],function(P){return[radOf(o2,P)-f*k*radOf(o3,P)];},src));
        }else{
          var sg=qm[3];pts(sg);
          ex.cons.push(fn([o2.c,o2.through,sg[0],sg[1]],function(P){return[radOf(o2,P)-f*k*hy(sub(P[sg[1]],P[sg[0]]))];},src));
        }
        return;
      }
      // касательная из точки A к окружности: T=касат A окр1 (вторая касательная из той же точки — на другой стороне)
      if((m=/^([A-Z])=(?:касат|tan)([A-Z])(?:окр|circle)(\d+)$/.exec(s))){
        var T=m[1],A2=m[2],o4=getCirc(parseInt(m[3],10));pts(T,A2);
        var kk=A2+'|'+o4.id;tanN[kk]=(tanN[kk]||0)+1;
        var sgn=tanN[kk]===1?1:-1;
        ex.cons.push(fn([T,A2,o4.c,o4.through],function(P){
          var C=P[o4.c],t=sub(P[T],C),u=sub(P[T],P[A2]),r=radOf(o4,P);
          var side=cr(sub(P[T],P[A2]),sub(C,P[A2]))/hy(sub(C,P[A2]));
          return[hy(t)-r,dt(t,u)/hy(t),Math.max(0,0.05*r-sgn*side)];
        },src));
        ex.segs.push([A2,T],[o4.c,T]);
        ex.marks.push({at:T,a:o4.c,b:A2});
        return;
      }
      // окр OA — окружность с центром O через A (получает ближайший свободный номер)
      if((m=/^(?:окр|circle)([A-Z])([A-Z])$/.exec(s))){
        var o5=getCirc(freeId());pts(m[1],m[2]);
        ex.cons.push(same(o5.c,m[1],src),same(o5.through,m[2],src));
        return;
      }
      if((m=/^([A-Z])(?:∈|на|in)([A-Z]{2})$/.exec(s))){
        pts(m[1],m[2]);ex.cons.push(onSeg(m[1],m[2][0],m[2][1],src));return;
      }
      if((m=/^([A-Z])=(?:сер|mid)([A-Z]{2})$/.exec(s))){
        var D=m[1],B=m[2][0],C=m[2][1];pts(D,m[2]);
        ex.cons.push(onSeg(D,B,C,src),eqLen([B,D],[D,C],src));return;
      }
      if((m=/^([A-Z])=(бис|bis|мед|med|выс|alt)([A-Z])([A-Z]{2})$/.exec(s))){
        var d=m[1],A=m[3],b=m[4][0],c=m[4][1];
        pts(d,A,m[4]);ex.segs.push([A,d]);
        if(m[2]==='бис'||m[2]==='bis'){
          ex.cons.push(onSeg(d,b,c,src),eqAng([b,A,d],[d,A,c],src));
        }else if(m[2]==='мед'||m[2]==='med'){
          ex.cons.push(onSeg(d,b,c,src),eqLen([b,d],[d,c],src));
        }else{
          ex.cons.push(fn([d,A,b,c],function(P){
            var bc=sub(P[c],P[b]);
            return[onLine(P,d,b,c),dt(sub(P[d],P[A]),bc)/hy(bc)];
          },src));
          ex.marks.push({at:d,a:A,b:b,c:c});ex.alts.push({D:d,B:b,C:c});
        }
        return;
      }
      if((m=/^([A-Z]{2})(?:⊥|⟂|перп|perp)([A-Z]{2})$/.exec(s))){
        var p1=m[1],p2=m[2];pts(p1,p2);
        ex.cons.push(fn([p1[0],p1[1],p2[0],p2[1]],function(P,L){
          var u=sub(P[p1[1]],P[p1[0]]),v2=sub(P[p2[1]],P[p2[0]]);
          return[dt(u,v2)/(hy(u)*hy(v2))*L];
        },src));
        var sh=null;L2(p1).forEach(function(x){if(p2.indexOf(x)>=0)sh=x;});
        if(sh)ex.marks.push({at:sh,a:p1.replace(sh,''),b:p2.replace(sh,'')});
        return;
      }
      if((m=/^([A-Z]{2})(?:∥|\|\||пар|par)([A-Z]{2})$/.exec(s))){
        var q1=m[1],q2=m[2];pts(q1,q2);
        ex.cons.push(fn([q1[0],q1[1],q2[0],q2[1]],function(P,L){
          var u=sub(P[q1[1]],P[q1[0]]),v2=sub(P[q2[1]],P[q2[0]]);
          return[cr(u,v2)/(hy(u)*hy(v2))*L];
        },src));
        ex.pars.push({a:q1,b:q2,n:ex.pars.length+1});
        return;
      }
      if((m=/^([A-Z])=([A-Z]{2})(?:∩|пересек|inter)([A-Z]{2})$/.exec(s))){
        var X=m[1],r1=m[2],r2=m[3];pts(X,r1,r2);
        ex.cons.push(fn([X,r1[0],r1[1],r2[0],r2[1]],function(P){
          return[onLine(P,X,r1[0],r1[1]),onLine(P,X,r2[0],r2[1])];
        },src));
        return;
      }
      if((m=/^([A-Z])=(?:опис|circ)([A-Z]{3})$/.exec(s))){
        var O=m[1],t=m[2];pts(O,t);
        ex.cons.push(fn([O,t[0],t[1],t[2]],function(P){
          return[hy(sub(P[O],P[t[0]]))-hy(sub(P[O],P[t[1]])),hy(sub(P[O],P[t[1]]))-hy(sub(P[O],P[t[2]]))];
        },src));
        ex.circles.push({c:O,through:t[0]});return;
      }
      if((m=/^([A-Z])=(?:впис|inc)([A-Z]{3})$/.exec(s))){
        var I=m[1],v3=m[2];pts(I,v3);
        ex.cons.push(eqAng([v3[1],v3[0],I],[I,v3[0],v3[2]],src),eqAng([v3[0],v3[1],I],[I,v3[1],v3[2]],src),eqAng([v3[0],v3[2],I],[I,v3[2],v3[1]],src));
        ex.segs.push([v3[0],I],[v3[1],I],[v3[2],I]);
        ex.circles.push({c:I,tan:[v3[0],v3[1]]});return;
      }
      out.push(raw);
    }catch(e){errors.push(raw.trim()+' → '+e.message);}
  });
  return{text:out.join('\n'),extra:ex,errors:errors};
}
window.GEOCONS={run:run};
})();
