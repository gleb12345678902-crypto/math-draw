/* Построения: середина, биссектриса, медиана, высота, перпендикуляр, параллельность,
   пересечение, окружности. Строки превращаются в условия для решателя. */
(function(){
'use strict';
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
  function pts(){for(var i=0;i<arguments.length;i++)L2(arguments[i]).forEach(function(c){if(ex.points.indexOf(c)<0)ex.points.push(c)});}
  text.split(/[\n;,]+/).forEach(function(raw){
    var s=raw.replace(/\s+/g,''),m;
    if(!s)return;
    try{
      if((m=/^([A-Z])(?:∈|на|in)([A-Z]{2})$/.exec(s))){
        pts(m[1],m[2]);ex.cons.push(onSeg(m[1],m[2][0],m[2][1],raw.trim()));return;
      }
      if((m=/^([A-Z])=(?:сер|mid)([A-Z]{2})$/.exec(s))){
        var D=m[1],B=m[2][0],C=m[2][1];pts(D,m[2]);
        ex.cons.push(onSeg(D,B,C,raw.trim()),eqLen([B,D],[D,C],raw.trim()));return;
      }
      if((m=/^([A-Z])=(бис|bis|мед|med|выс|alt)([A-Z])([A-Z]{2})$/.exec(s))){
        var d=m[1],A=m[3],b=m[4][0],c=m[4][1],src=raw.trim();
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
          var u=sub(P[p1[1]],P[p1[0]]),v=sub(P[p2[1]],P[p2[0]]);
          return[dt(u,v)/(hy(u)*hy(v))*L];
        },raw.trim()));
        var sh=null;L2(p1).forEach(function(x){if(p2.indexOf(x)>=0)sh=x;});
        if(sh)ex.marks.push({at:sh,a:p1.replace(sh,''),b:p2.replace(sh,'')});
        return;
      }
      if((m=/^([A-Z]{2})(?:∥|\|\||пар|par)([A-Z]{2})$/.exec(s))){
        var q1=m[1],q2=m[2];pts(q1,q2);
        ex.cons.push(fn([q1[0],q1[1],q2[0],q2[1]],function(P,L){
          var u=sub(P[q1[1]],P[q1[0]]),v=sub(P[q2[1]],P[q2[0]]);
          return[cr(u,v)/(hy(u)*hy(v))*L];
        },raw.trim()));
        ex.pars.push({a:q1,b:q2,n:ex.pars.length+1});
        return;
      }
      if((m=/^([A-Z])=([A-Z]{2})(?:∩|пересек|inter)([A-Z]{2})$/.exec(s))){
        var X=m[1],r1=m[2],r2=m[3];pts(X,r1,r2);
        ex.cons.push(fn([X,r1[0],r1[1],r2[0],r2[1]],function(P){
          return[onLine(P,X,r1[0],r1[1]),onLine(P,X,r2[0],r2[1])];
        },raw.trim()));
        return;
      }
      if((m=/^([A-Z])=(?:опис|circ)([A-Z]{3})$/.exec(s))){
        var O=m[1],t=m[2];pts(O,t);
        ex.cons.push(fn([O,t[0],t[1],t[2]],function(P){
          return[hy(sub(P[O],P[t[0]]))-hy(sub(P[O],P[t[1]])),hy(sub(P[O],P[t[1]]))-hy(sub(P[O],P[t[2]]))];
        },raw.trim()));
        ex.circles.push({c:O,through:t[0]});return;
      }
      if((m=/^([A-Z])=(?:впис|inc)([A-Z]{3})$/.exec(s))){
        var I=m[1],v=m[2],sr=raw.trim();pts(I,v);
        ex.cons.push(eqAng([v[1],v[0],I],[I,v[0],v[2]],sr),eqAng([v[0],v[1],I],[I,v[1],v[2]],sr),eqAng([v[0],v[2],I],[I,v[2],v[1]],sr));
        ex.segs.push([v[0],I],[v[1],I],[v[2],I]);
        ex.circles.push({c:I,tan:[v[0],v[1]]});return;
      }
      if((m=/^(?:окр|circle)([A-Z])([A-Z])$/.exec(s))){
        pts(m[1],m[2]);ex.circles.push({c:m[1],through:m[2]});return;
      }
      out.push(raw);
    }catch(e){errors.push(raw.trim()+' → '+e.message);}
  });
  return{text:out.join('\n'),extra:ex,errors:errors};
}
window.GEOCONS={run:run};
})();
