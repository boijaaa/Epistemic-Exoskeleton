// Node.js. Each vertex is the incoming carry and a digit pair.
// The outgoing multiset has multiplicities k,k,1. Remove the final
// edge and reserve a prefix, then use Hierholzer on the remaining graph.
const generate = (b,k)=>{
let L=[],H=[],P=[];for(let i=0;i<b*b;i++){let s=Math.floor(i/b)+i%b;(s<b-1?L:s==b-1?P:H).push(i)}
let a=L.concat(H,P),n=a.length,p=n-b,m=L.length,r=2*k+1,E=Array.from({length:2*n},()=>[]),add=(v,c,x,y,z)=>{for(let j=0;j<r;j++)E[v].push(c*n+(j<k?x:j<2*k?y:z)%n)}
for(let c=0;c<2;c++){
if(b==2){let l=c*4+c,h=(1-c)*4+c;add(l,c,1-c,2,3);add(h,c,3,c,2);add(4*c+2,c,3,1-c,c);add(4*c+3,c,c,2,1-c);continue}
let M=new Map;for(let i=0;i<m;i++)M.set(c*n+c*m+i,c*m+i+1)
if(!c){M.set(n,p-1);M.set(p,p);M.set(p+1,p+1)}
let S=Array.from(a.keys()).filter(i=>![...M.values()].includes(i))
for(let v=0;v<2*n;v++){let i=v%n;if((i<m?0:i<p?1:Math.floor(v/n))!=c)continue;let j=M.get(v)??S.shift();add(v,c,j,j+1,j+2)}
}
let cut=(u,v)=>{let i=E[u].indexOf(v);if(i<0)throw Error('edge');E[u].splice(i,1)}
cut(n,p);let w=[p];for(let j=0;j<2*k;j++){let v=b==2?p+1-j%2:p+Number(j>=k);cut(w.at(-1),v);w.push(v)}
let t=[w.pop()],out=[];while(t.length){let e=E[t.at(-1)];if(e.length)t.push(e.pop());else out.push(t.pop())}
w=w.concat(out.reverse());if(w.length!=2*n*r||w.at(-1)!=n)throw Error('length')
let c=0,X='',Y='',Z='';for(let v of w){if(c!=Math.floor(v/n))throw Error('state');let x=Math.floor(a[v%n]/b),y=a[v%n]%b,s=x+y+c;c=+(s>=b);X=String.fromCharCode(65+x)+X;Y=String.fromCharCode(65+y)+Y;Z=String.fromCharCode(65+s%b)+Z}return [X,Y,Z].map(s=>Array.from(s,t=>t.charCodeAt(0)-65))}
for(let b=2;b<=30;b++) for(let k=1;k<=10;k++){
 const [x,y,z]=generate(b,k), counts=new Map()
 let c=0
 for(let i=x.length-1;i>=0;i--){
  const key=[x[i],y[i],c].join(',')
  counts.set(key,(counts.get(key)||0)+1)
  const t=x[i]+y[i]+c
  if(t%b!==z[i])throw Error('wrong output')
  c=+(t>=b)
 }
 if(counts.size!==2*b*b||[...counts.values()].some(n=>n!==2*k+1))throw Error('multiplicity')
}
const fs=require('fs')
if(generate(10,1).map(a=>a.join('')).join('\n')!==fs.readFileSync('decimal.txt','utf8').trim())throw Error('witness')
console.log('290 constructions and decimal witness OK')
