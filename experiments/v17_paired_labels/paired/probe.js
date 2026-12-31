function verify() {
  const ok=x=>{if (!x) throw Error("check failed")}
  const mul=([x,y],[a,b])=>[x*a-y*b,x*b+y*a]
  function pow(z,n) {
    let w=[1n,0n]
    for (let j=0;j<n;j++) w=mul(w,z)
    return w
  }
  const norm=([x,y])=>x*x+y*y
  function A(b,s) {
    let [x,y]=mul(b,s)
    return norm([1n-x,y])
  }
  function sqrt(n) {
    let x=1n
    while(x*x<n) x*=2n
    while (x*x>n) x=(x+n/x)/2n
    ok(x*x===n)
    return x
  }
  function query(rows) {
    const [a,b,c]=rows, d=(c-2n*b+a)/2n
    const x=(d+a-b)/2n, y=sqrt(d-x*x)
    const options=[[x,y],[x,-y]]
    // Form an integral direction from one candidate. Only rows enter here.
    const direction=[x,-y]
    const predicted=options.map(z=>A(z,direction))
    ok(predicted[0]!==predicted[1])
    return [direction,predicted]
  }
  let same=0,separated=0
  for (let k=1;k<=64;k++) {
    const t=mul(pow([3n,2n],6),pow([3n,-2n],6+30*k))
    const [x,y]=mul(t,[-1n-432n*t[0],-432n*t[1]])
    const bs=[[x,y],[x,-y]]
    const rows=bs.map(z=>[0n,1n,2n].map(n=>A(z,[n,0n])))
    ok(rows[0].every((v,i)=>v===rows[1][i]))
    same++
    const [s,pred]=query(rows[0])
    const actual=bs.map(z=>A(z,s))
    ok(actual[0]!==actual[1] && actual.every(v=>pred.includes(v)))
    separated++
  }
  let recovered=0,control=0, columns=0
  for (const ell of [5,7,11,13,17,19,23,29]) {
    const m=2*ell
    for (let s=0;s<m;s++) for (let h of [6,12,36]) {
      // Write a local model element as a valuation and a phase modulo m.
      function sample(t,ns) {
        let rows=[]
        for (const n of ns) for (let z=0;z<m;z++)
          rows.push([n*h,(z+n*t)%m,4*n*h,(z+4*n*t)%m])
        return rows
      }
      const column=(S,i)=>S.map(a=>a.slice(i,i+2).join(",")).sort().join("/")
      function first(S) {
        const C=S.filter(([a,b,c,d])=>a>0 && c===4*a && d===(4*b)%m)
        return C.sort((a,b)=>a[0]-b[0])[0].slice(0,2)
      }
      const S=sample(s,[0,1,2,3]), T=sample((s+1)%m,[0,1,2,3])
      ok(column(S,0)===column(T,0) && column(S,2)===column(T,2))
      columns++
      const [a,b]=first(S)
      ok(a===h && b===s)
      recovered++
      const [u,v]=first(sample(s,[0,2,4,6]))
      ok(u===2*h && v===2*s%m)
      control++
    }
  }
  return {same,separated,columns,recovered,control}
}
console.log(verify())
