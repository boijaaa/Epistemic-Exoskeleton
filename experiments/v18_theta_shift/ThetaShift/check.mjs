// Exact evaluation on s^2=t^3+1, P=(78,sqrt(474553)).
// Node.js, no dependencies. The output samples are not an existence proof.
const D=474553n;
function check(b) {if(!b) throw Error("arithmetic verification failed")}
function mod(a,M) {return ((a%M)+M)%M}
function inv(a,M) {
  let b=M,c=1n,d=0n;a=mod(a,M)
  while (b) {const q=a/b;[a,b]=[b,a-q*b];[c,d]=[d,c-q*d]}
  check(a===1n);return mod(c,M)
}
function xmul(m,p,N,root){
  let y=root,z=p
  check((y*y-D)%p===0n)
  for(let k=1;k<N;k++){
    y+=z*mod(((D-y*y)/z)*inv(2n*y,p),p);z*=p
  }
  check((y*y-D)%z===0n)
  const x=78n,h=inv(2n*y,z),T=new Map([
    [0n,0n],[1n,1n],[2n,2n*y%z],[3n,(3n*x**4n+12n*x)%z],
    [4n,4n*y*(x**6n+20n*x**3n-8n)%z]])
  function f(j){
    if(T.has(j))return T.get(j)
    let i=j/2n,v=j%2n?
      f(i+2n)*f(i)**3n-f(i-1n)*f(i+1n)**3n:
      h*f(i)*(f(i+2n)*f(i-1n)**2n-f(i-2n)*f(i+1n)**2n)
    v=mod(v,z); T.set(j,v);return v
  }
  return mod(x-f(m-1n)*f(m+1n)*inv(f(m)**2n,z),z)
}
function vp(x,p){
  if(!x) throw Error('insufficient precision')
  let k=0
  while (x%p===0n){k++; x/=p}
  return k
}
function coeff(t){
  const a=-2n*(t**6n+20n*t**3n-8n),b=t**3n*(t**3n-8n)**3n
  const c4=16n*(a*a-3n*b),delta=16n*b*b*(a*a-4n*b)
  check(delta===4096n*t**6n*(t**3n-8n)**6n*(1n+t**3n)**3n)
  return {a,b,c4,delta}
}
const E=coeff(10n)
check(E.delta%17n!==0n)
let count=1,Xcount=1
for(let x=0n;x<17n;x++) for(let y=0n;y<17n;y++){
  if((y*y-x**3n-E.a*x*x-E.b*x)%17n===0n) count++
  if((y*y-x**3n-1n)%17n===0n) Xcount++
}
check(count===24&&Xcount===18)
const rows=[]
for(let n=0;n<=32;n++){
  const m=13n**BigInt(5*n)*[1n,31n,7n][n%3]
  check(m%18n===1n&&vp(m,13n)===5*n)
  let a=xmul(m,13n,5*n+4,1n), b=xmul(m,3n,4,1n),c=xmul(m,17n,1,7n)
  check(vp(a,13n)===1+5*n && vp(b,3n)===1 && c===10n)
  const e=coeff(a), A=vp(e.delta,13n)-3*vp(e.c4,13n)
  check(A===6+30*n&&coeff(b).c4%3n!==0n&&A%10===6&&4*A%10===4)
  rows.push([n,3*n,vp(a,13n),vp(b,3n),Number(c),A,Math.floor(A/10),Math.floor(4*A/10),A%10,4*A%10])
}
console.log("#X(F17)="+Xcount+", #E(F17)="+count)
console.log("n,k,v13(t),v3(t),t%17,A,m1,m2,10g1,10g2")
for(const r of rows)console.log(r.join(','))

function prime(r){for(let k=2;k*k<=r;k++)if(r%k===0)return false;return r>1}
const B=(5n*7n*11n*17n*19n*23n*29n*31n*37n*41n*43n*47n)**6n
const S=[[59,4],[67,27],[89,19],[103,49],[137,56],[173,35],[211,15],[223,3],[241,54],[271,113],[281,15],[293,123],[331,94],[379,117],[419,132],[421,120],[443,10],[463,21],[487,152],[547,182],[569,24],[571,223],[619,271],[631,159],[659,194],[691,101],[727,100],[929,403],[997,63],[1019,471],[1093,120],[1109,110],[1201,214],[1301,555],[1399,67],[1409,696],[1621,78],[1663,818],[1733,38],[1831,18]]
const product=S.reduce((p,[r])=>p*BigInt(r),1n)
check(new Set(S.map(x=>x[0])).size===S.length && product>=13n**96n)
function test_pole(m,j,b){
  const r=BigInt(j)
  check(prime(j)&&j>=5&&j!==13)
  const t=xmul(m,r,3,BigInt(b))
  check(t!==0n && t**3n!==8n)
  const e=coeff(t)
  // v_r(Delta)=6 on this lift is stable at precision r^3
  // as the three factors have exponents 6, 6, 3 and r>3.
  check(e.c4%r!==0n && vp(e.delta,r)===6)
  return t
}
check(test_pole(13n**5n*31n,4463,3025)===59736197269n)
console.log("Single witness for k=3, r=4463. OK.")
console.log("Forty primes. Product="+product)
for(let n=0;n<=32;n++){
  const m=B*13n**BigInt(5*n)*[1n,31n,7n][n%3]
  check(m%18n===1n&&vp(m,13n)===5*n)
  const t=xmul(m,13n,5*n+4,1n)
  check(vp(t,13n)===1+5*n && vp(xmul(m,3n,4,1n),3n)===1 && xmul(m,17n,1,7n)===10n)
  for (const [j,b] of S)test_pole(m,j,b)
  console.log("B-family n="+n+", k="+(3*n)+", A="+(6+30*n)+", 40/40 exterior orders = -6")
}
