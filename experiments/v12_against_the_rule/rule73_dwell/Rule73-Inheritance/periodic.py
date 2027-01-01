"""Finite labels from the moving wall; excludes periodic observation tails without assuming periodic hidden bits."""
from itertools import product
def words(n,pre='',last=2):
    if n==0:
        # 11,000,10101 forbidden; primitive, canonical rotation beginning at a 1.
        if all((pre+pre+pre).find(k)<0 for k in ('11','000','10101')) and all(pre[j:]+pre[:j]>pre for j in range(1,len(pre)) if pre[j]=='1'):yield pre
    if n>=3:yield from words(n-3,pre+'100',3)
    if n>=2 and last==3:yield from words(n-2,pre+'10',2)
def nexts(x,n):
    for c in ([0,2,3,6,7] if x>>(n-1) else [0,2,6]):
        v=((c<<n)|x)<<11|0b10000000101
        for _ in range(7):v=~(v|v>>1|v>>2)|((v>>1)&(v^(v>>2)))
        yield v&((1<<n)-1)
def graph():
    z=1
    for t in range(31):
        l=z<<1|(z>>1&1);r=z>>1
        z=~(l|z|r)|(z&(l^r))
    x=int(''.join(str(z>>j&1)for j in range(2,12)),2)
    assert x==8
    todo={x}; g={}
    while todo:
        x=todo.pop()
        g[x]=set(nexts(x,10))
        todo.update(g[x]-g.keys())
    assert len(g)==36
    obs={(x,str(x&1))for x in g}
    for _ in range(4):obs={(v,s+str(v&1))for x,s in obs for v in g[x]}
    assert all(all(k not in w for k in ('11','000','10101'))for _,w in obs)
    return g
G=graph()
def lift(w,nmax=56,cap=5000):
    A=[{s for s in G if s&1==int(v)}for v in w]
    for n in range(10,nmax+1,2):
        if n>10:
            A=[{x|(c<<(n-2))for x in u for c in ([0,2,3] if x>>(n-3) else [0,2])}for u in A]
        adj=G if n==10 else {x:set(nexts(x,n))for x in set.union(*A)}
        while True:
            old=sum(map(len,A))
            for i in range(len(A)):
                A[i]={b for a in A[i-1] for b in adj[a]&A[i]}
            for i in reversed(range(len(A))):
                A[i]={a for a in A[i] if adj[a]&A[(i+1)%len(A)]}
            c=sum(map(len,A))
            if c==old or c==0:break
        if c==0 or c>=cap:break
    return n,c,A,adj
def certify():
    n,c,A,adj=lift('10010')
    assert n==56 and c==66
    print('sizes',list(map(len,A)))
    mask=(1<<47)-1
    def proj(x):return x&mask
    H={}
    for i,s in enumerate(A):
        for x in s:
            H.setdefault(proj(x),set()).update(proj(y)for y in adj[x]&A[(i+1)%5])
    print(len(H),sum(map(len,H.values())))
    assert len(H)==15 and sum(map(len,H.values()))==15
    x=min(H); seen=[]
    for i in range(15):
        seen.append(x);x,=H[x]
    assert len(set(seen))==15 and x==seen[0]
    for k in (1,4,5,6,7,8,9,10,11,12,16,32,47):
        v=[x&((1<<k)-1)for x in seen]
        print(k,min(p for p in (1,3,5,15)if v==v[p:]+v[:p]))
if __name__=='__main__':
    certify()
    for p in range(1,36):
        q=[(w, *lift(w,110)[:2])for w in words(p)]
        print(p,len(q),max((n for w,n,c in q if not c),default=0),[w for w,n,c in q if c],flush=True)
def interior():
    n,c,A,adj=lift('10010',82,6000)
    assert (n,c)==(82,5604)
    M=(1<<47)-1
    phase=min(x&M for x in A[0])
    B={x:{x}for x in A[0]if x&M==phase}
    assert len(B)==392
    print('marked phase',format(phase,'047b'))
    for j in range(15): B={a:{y for x in b for y in adj[x]&A[(j+1)%5]} for a,b in B.items()}
    assert set.union(*B.values())==B.keys()
    assert all(x not in b for x,b in B.items())
    print('No recurrence at lag 15 in this phase at width 82')
if __name__=='__main__':interior()
