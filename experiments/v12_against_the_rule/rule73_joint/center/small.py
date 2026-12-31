"""Independent direct-product check of the fully excluded least periods.
At most seven new clocks are needed here. Uses Python 3.10+.
"""
from itertools import product
from math import lcm
import csv
from pathlib import Path

def cycles(n):
    # enumerate by the time to the next firing
    def add(u,first,w):
        if len(u)==n:
            if first==w and all(u[d:]+u[:d]!=u for d in range(1,n)):
                x=u*(1+n%2)
                yield min(x[d:]+x[:d] for d in range(0,len(x),2))
            return
        for h in ([w-1] if w else [1,2]):
            yield from add(u+(int(w==0),),first,h)
    return {s for k in range(3) for s in add((),k,k)}

def strip(a,b,w):
    N=len(b)
    g={}
    for j in range(N):
        for waits in product(range(3),repeat=w):
            r=(b[j],)+tuple(int(h==0) for h in waits)
            if b[j] and not b[(j+2+(a[j]^r[1]))%N]:continue
            out=set()
            for ext in (0,1):
                y=r+(ext,)
                nxt=tuple(h-1 if h else 1+(y[i]^y[i+2]) for i,h in enumerate(waits))
                out.add(((j+1)%N,nxt))
            g[j,waits]=out
    while True:
        new={v:g[v]&g.keys() for v in g if g[v]&g.keys()}
        if len(new)==len(g):break
        g=new
    return new

def infer(a,b,phase):
    N=len(a)
    for w in range(1,8):
        g=strip(a,b,w)
        if not g:return None,0
        S={z for z in g if z[0]==phase}
        visited={}; hist=[]
        while frozenset(S) not in visited:
            visited[frozenset(S)]=len(hist)
            hist.append({int(z[1][0]==0) for z in S})
            S=set.union(*(g[z] for z in S))
        start=visited[frozenset(S)]
        if not all(len(j)==1 for j in hist[start:]):continue
        y=[None]*N
        for j in range(start,len(hist)):
            y[(phase+j)%N]=next(iter(hist[j]))
        assert all(j is not None for j in y)
        assert all(hist[j]=={y[(phase+j)%N]} for j in range(start,len(hist)))
        d=max((j+1 for j in range(start) if hist[j]!={y[(phase+j)%N]}),default=0)
        return tuple(y),d
    raise ValueError(('unresolved',a,b))

def verify(first):
    N=len(first)
    cols=[(0,1)*(N//2),first]
    t=0;seen={}
    while True:
        a,b=cols[-2:]
        state=(a,b,t%N)
        if state in seen:break
        seen[state]=len(cols)-2,t
        c,d=infer(a,b,t%N)
        if not c:return 'impossible'
        cols.append(c);t+=d
    start,u=seen[state]
    S=len(cols)-2-start
    assert 2*(t-u)<7*S
    for off in range(0,N,2):
        def allowed(m):
            return tuple(cols[start+(2*m+j-start)%S][(7*m+3+off)%N]
                         for j in (-2,-1,0))==(0,1,1)
        assert not all(allowed(m) for m in range(start+2,start+2+lcm(S,N)))
    return 'wall'

if __name__=='__main__':
    base=Path(__file__).resolve().parent
    with open(base/'counts.csv') as f: rows={int(r['least_period']):r for r in csv.DictReader(f)}
    for n in [1,2,3,4,5,6,9,10,11,12,13,16,17,19,21]:
        answers=[verify(c) for c in cycles(n)]
        print(n,len(answers),answers.count('impossible'),answers.count('wall'))
        for a in ['impossible','wall']:
            assert int(rows[n][a])==answers.count(a)
