"""Certified finite-strip recipe. External clocks are fixed by the wall theorem.
For a single n, the constructed path can be compressed as (b,n,direction,t).
The extra return arc is only used to close an Euler tour, not as a CA step.
"""
from math import ceil
from mirror import hit as ring_hit, cutoff
from collections import Counter
if not __debug__:raise RuntimeError('Enable checks')
tab=(5,3,1,10,9,8,5,12,4,10,6,2)
def wall(b,t):
    assert t<=7*b//2
    z=t-2*b
    if z<0:return 1-t%2
    if z==0:return t%2
    if z==1:return 1
    return 1-(tab[(z-2)%12]>>(t%4)&1)

def budget(b,n,d):
    return 11*b//2-2-(5 if d>0 else 3)*n

def width(t,n,d):
    return max(n+1,(2*(t+2+(5 if d>0 else 3)*n)+10)//11)

def initial(b):
    return ((1<<b)-2,1,0)

def transition(b,q):
    # Two adjacent firing masks on clocks 0..b-1 and the saturated time
    # of the prescribed boundary generator. No choices of right inputs.
    a,y,s=q
    last=7*b//2
    h=wall(b,s) if s<=last else 0
    r=(a>>1)|(h<<(b-1))
    l=(a<<1)|((a>>1)&1)
    return a&r,(y,~(y|(a&(l^r)))&((1<<b)-1),min(s+1,last+1))

def stream(b):
    q=initial(b)
    for s in range(11*b//2+1):
        event,q=transition(b,q)
        yield event

def shortest(b,n,d):
    assert b>n>=1 and d in (1,-1)
    limit=budget(b,n,d)
    hist=[]
    for s,j in enumerate(stream(b)):
        hist.append(j)
        if s<3*n:continue
        t=s-3*n
        if t>limit:return None
        T=t if d==1 else s
        if all(hist[T+3*d*i]>>i&1 for i in range(n+1)):return t

def target(b,q,n,d):
    for j in range(3*n+1):
        event,q=transition(b,q)
        if j%3==0:
            i=j//3 if d==1 else n-j//3
            if not (event>>i)&1:return False
    return True

def euler(b,n,d,t):
    # Create actual state arcs, forget order, add one artificial return.
    root=initial(b)
    edges=[]
    q=root
    for _ in range(t):
        _,r=transition(b,q)
        edges.append((q,r,1))
        q=r
    assert target(b,q,n,d)
    edges.append((q,root,0))
    edges.reverse()
    assert Counter(x for x,y,c in edges)==Counter(y for x,y,c in edges)
    # Hierholzer's algorithm on a multigraph. Check that no detached
    # components are left, rotate at the unique zero-cost return and replay.
    adj={}
    for x,y,c in edges:
        adj.setdefault(x,[]).append((y,c))
    stack=[(root,None)];tour=[]
    while stack:
        x,c=stack[-1]
        if adj[x]: stack.append(adj[x].pop())
        else: tour.append(stack.pop())
    tour=tour[-2::-1]
    assert len(tour)==len(edges)
    pivot=tour.index((root,0))
    path=tour[pivot+1:]+tour[:pivot]
    q=root
    for x,c in path:
        assert c==1 and transition(b,q)[1]==x
        q=x
    assert target(b,q,n,d) and len(path)==t<=budget(b,n,d)

def records():
    d=None
    for line in open('upper_bounds.txt'):
        if line.startswith(('in','out')):
            d=1 if line.startswith('out') else -1
            continue
        n,num,t,gap=map(int,line.split())
        yield d,n,num,t,gap
if __name__=='__main__':
    print('direction,n,first_start,first_finish,count,gap,wall_width,wall_limit,mirror_width')
    for d,n,num,t,gap in records():
        b=width(t,n,d)
        r=max(n+1,(t+2+(5 if d>0 else 3)*n)//4+1)
        assert budget(b,n,d)>=t and (b==n+1 or budget(b-1,n,d)<t)
        assert cutoff(r,n,d)>=t and (r==n+1 or cutoff(r-1,n,d)<t)
        if t<=180000:
            assert shortest(b,n,d)==t
            if b>n+1:assert shortest(b-1,n,d) is None
            if t<=12000:euler(b,n,d,t)
        if t<=10000: assert ring_hit(r,n,d,cutoff(r,n,d))==t
        print('out' if d==1 else 'in',n,t,t+3*n,num,gap,b,budget(b,n,d),r,sep=',')
