"""Exact finite formula for b>m>=2. The outer enumeration is exponential.
No floating point or external package. Use small inputs for this verifier.
"""
from collections import Counter,defaultdict
from itertools import combinations,product
from lift import bound

def partitions(b):
    Q=[]
    def rec(d):
        if d==b:
            yield tuple(tuple(g) for g in Q)
            return
        for g in Q:
            g.append(d)
            yield from rec(d+1)
            g.pop()
        Q.append([d])
        yield from rec(d+1)
        Q.pop()
    yield from rec(0)

def rigid(P):
    m=len(P)
    b=sum(map(len,P[0]))
    used=[0]*b
    todo=[]
    for r,row in enumerate(P):
        for g in row:
            if 0 in g:
                for i in g:used[i]|=1<<r
            else:todo.append(g)
    def rec(k):
        if k==len(todo):return 1
        best=m+1
        for j in range(k,len(todo)):
            u=(1<<m)-1
            for i in todo[j]:u&=~used[i]
            if not u:return 0
            if u.bit_count()<best:
                pos=j;best=u.bit_count();opts=u
                if best==1:break
        todo[k],todo[pos]=todo[pos],todo[k]
        g=todo[k];total=0
        while opts and total<2:
            c=opts&-opts;opts-=c
            for i in g:used[i]^=c
            total+=rec(k+1)
            for i in g:used[i]^=c
        todo[k],todo[pos]=todo[pos],todo[k]
        return min(2,total)
    return rec(0)==1

def circulation(n,arcs):
    """Min-cost integral circulation with lower bounds and initial costs 0,1."""
    s,t=n,n+1
    n+=2
    excess=[0]*n;edges=[];cost=0
    def add(i,j,cap,c):
        edges.extend(([i,j,cap,c],[j,i,0,-c]))
    for i,j,l,h,c in arcs:
        if h<l:return None
        excess[j]+=l;excess[i]-=l
        cost+=l*c;add(i,j,h-l,c)
    target=0
    for i,v in enumerate(excess):
        if v>0:add(s,i,v,0);target+=v
        elif v<0:add(i,t,-v,0)
    while target:
        dist=[None]*n;pred=[None]*n;dist[s]=0
        for _ in range(n-1):
            changed=False
            for a,(i,j,cap,c) in enumerate(edges):
                if cap and dist[i]!=None and (dist[j]==None or dist[j]>dist[i]+c):
                    changed=True;pred[j]=a;dist[j]=dist[i]+c
            if not changed:break
        if dist[t] is None:return None
        j=t;delta=target;path=[]
        while j!=s:
            k=pred[j];path.append(k)
            delta=min(delta,edges[k][2]);j=edges[k][0]
        for k in path:edges[k][2]-=delta;edges[k^1][2]+=delta
        target-=delta;cost+=delta*dist[t]
    return cost

def fixed(b,P,H):
    """Excess over mb, before the last digit, for a connected support."""
    m=len(P)
    V=[(r,g) for r,row in enumerate(P) for g in row]
    k=len(V)
    adj=[set() for _ in V]
    for i,j in H:
        adj[i].add(j);adj[j].add(i)
    reach={0};queue=[0]
    for i in queue:
        for j in adj[i]:
            if j not in reach:reach.add(j);queue.append(j)
    if len(reach)<k:return None
    s=2*k+k*m;t=s+1
    M=m*b
    arcs=[(t,s,1,1,0)]
    for i,(r,g) in enumerate(V):
        arcs.append((i+k,i,len(g)-1,M,0))
        if r==0:arcs.append((s,i,0,1,0))
        arcs.append((i,t,0,1,0))
        for a,c in Counter((m*d+r)//b for d in g).items():
            arcs.append((i,2*k+i*m+a,c,c,0))
    for i,j in H:
        arcs.append((2*k+i*m+V[j][0],j,1,M,0))
        arcs.append((i,j+k,0,M,1))
    return circulation(t+1,arcs)

def supports(b,P):
    m=len(P)
    V=[(r,g) for r,row in enumerate(P) for g in row]
    blocks=defaultdict(list)
    for i,(r,g) in enumerate(V):blocks[r].append(i)
    calls=[]
    for i,(r,g) in enumerate(V):
        for u,c in Counter((m*d+r)//b for d in g).items():
            calls.append((i,blocks[u],c))
    def rec(t,H):
        if t==len(calls):
            yield H
            return
        i,Q,c=calls[t]
        for n in range(1,min(c,len(Q))+1):
            for dest in combinations(Q,n):
                yield from rec(t+1,H+[(i,j) for j in dest])
    yield from rec(0,[])

def exact(b,m):
    assert 2<=m<b
    best=2*m*b-m+1
    rows=sorted(partitions(b),key=len,reverse=True)
    for P in product(rows,repeat=m):
        G=sum(map(len,P))
        if G>bound(b,m) or 1+2*m*b-G>=best:continue
        if not rigid(P):continue
        for H in supports(b,P):
            e=fixed(b,P,H)
            if e is not None:
                assert e>=m*b-G
                best=min(best,1+m*b+e)
                if best==1+2*m*b-bound(b,m):return best
                if best==1+2*m*b-G:break
    return best

if __name__=='__main__':
    import sys
    if len(sys.argv)==3:print(exact(*map(int,sys.argv[1:])))
    else:
        for (b,m),L in [((3,2),9),((4,2),12),((4,3),18),((5,3),22)]:
            x=exact(b,m)
            assert x==L
            print(b,m,x)
