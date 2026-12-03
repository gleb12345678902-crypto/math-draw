/* Предобработка: имена-переменные (α, β, λ ...) превращаются в обычные условия + список подписей */
(function(){
'use strict';
var QT=/^(∠|угл|угол|уг|angle)?([A-Z]{2,3})$/;
function isVar(t){return /^[α-ω][0-9]*$/.test(t);}
function prep(text){
  var vars={},names=[],errors=[],out=[];
  text=text.replace(/(\d),(\d)/g,'$1.$2');
  text.split(/[\n;,]+/).forEach(function(raw){
    var s=raw.replace(/\s+/g,'').replace(/≤/g,'<=').replace(/≥/g,'>=').replace(/°|град/g,'');
    if(!/[α-ω]/.test(s)){out.push(raw);return;}
    try{
      var tk=s.split(/(<=|>=|=|<|>)/),terms=[],ops=[],i;
      for(i=0;i<tk.length;i++)(i%2?ops:terms).push(tk[i]);
      var vs=terms.filter(isVar);
      if(vs.length!==1)throw new Error('в строке должна быть одна греческая буква-имя, например α=угл ABC');
      var v=vs[0],others=terms.filter(function(t){return !isVar(t)});
      if(!ops.every(function(o){return o==='='})){
        if(!vars[v])throw new Error(v+' ещё не привязана, сначала напиши '+v+'=угл ABC');
        var str='';
        terms.forEach(function(t,k){str+=(k?ops[k-1]:'')+(isVar(t)?vars[v].tok:t);});
        out.push(str);return;
      }
      var qs=others.filter(function(t){return QT.test(t)}),list=others.slice();
      if(!vars[v]){
        if(!qs.length)throw new Error(v+'=… нужно привязать к углу или стороне, например '+v+'=угл ABC');
        vars[v]={tok:qs[0]};
      }else list.unshift(vars[v].tok);
      qs.forEach(function(t){
        var m=QT.exec(t);
        names.push({name:v,kind:m[1]?'ang':'len',pts:m[2].split('')});
      });
      if(list.length>=2)out.push(list.join('='));
      else out.push(list[0].replace(/[^A-Z]/g,''));
    }catch(e){errors.push(raw.trim()+' → '+e.message);}
  });
  return{text:out.join('\n'),names:names,errors:errors};
}
window.GEOPREP={prep:prep};
})();
