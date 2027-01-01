"""Eventual pure bounces force short gaps. CPython 3.10+, no dependencies."""
import sys
from itertools import product
sys.setrecursionlimit(200_000)

def scc(graph):
    number,low,stack,active={},{},[],set()
    def visit(x):
        number[x]=len(number);low[x]=number[x]
        stack.append(x);active.add(x)
        for y in graph[x]:
            if y not in number:
                yield from visit(y)
                low[x]=min(low[x],low[y])
            elif y in active:
                low[x]=min(low[x],number[y])
        if low[x]==number[x]:
            c=set()
            while stack:
                y=stack.pop();active.remove(y);c.add(y)
                if y==x:break
            yield c
    for x in graph:
        if x not in number:yield from visit(x)

def edges(p,w):
    for right in range(1+(w[-1]==0)):
        f=(p,)+tuple(int(y==0) for y in w)+(right,)
        if not p and f[1] and not f[2]:
            continue
        yield 1-p,tuple(y-1 if y else 1+(f[j]^f[j+2]) for j,y in enumerate(w))

def extend(prev):
    vertices={(p,w+(x,)) for p,w in prev for x in range(3)}
    graph={(p,w):set(edges(p,w))&vertices for p,w in vertices}
    return {u:graph[u]&c for c in scc(graph) if len(c)>1 for u in c}

def next_hits(G,D,S):
    out={}
    for dt in range(1,len(G)+2):
        S={v for u in S for v in G[u]}
        if S&D:
            assert dt>=6 and dt%2==0
            out[(dt-4)//2]=S&D
        S-=D
        if not S:return out
    raise AssertionError('A reachable D-free cycle survived')

def main():
    G={(0,()),(1,())}
    for n in range(1,12):
        G=extend(G)
    print('vertices',len(G),'components',sorted(len(c) for c in scc(G)))
    D={u for u in G if u[0]==0 and u[1][:2]==(0,0)}
    print('D vertices',len(D))
    first=next_hits(G,D,D)
    assert sorted(first)==list(range(1,11))
    for k,S in sorted(first.items()):
        words=next_hits(G,D,S)
        print('k',k,'possible next',sorted(words))
        assert sorted(words)==([1,2,3] if k==1 else list(range(1,11)) if k==2 else [2,3] if k<=4 else [2])
    states={u for u in G if u not in D}
    for n in range(1,100):
        states={v for u in states for v in G[u]}-D
        if len(states)<=2:break
    print('D-free prefix steps tested',n,'remaining targets',len(states))
    assert len(states)==2
    assert all(all(v in states for v in G[u]) for u in states)
    print('max gap',max(2*k+4 for k in first))

if __name__=='__main__':main()

def density():
    G={(0,()),(1,())}
    for n in range(1,15):G=extend(G)
    components=sorted(scc(G),key=len)
    assert list(map(len,components))==[2,17211]
    C=components[-1]
    D={u for u in C if u[0]==0 and u[1][:2]==(0,0)}
    # Verify an integer potential for 2 - 25 [source is D].
    height={u:0 for u in C}
    active=C
    for _ in range(100):
        new=set()
        for u in active:
            h=height[u]+2-25*(u in D)
            for v in G[u]:
                if height[v]<h:
                    height[v]=h;new.add(v)
        active=new
        if not active:break
    assert all(height[v]-height[u]>=2-25*(u in D) for u in C for v in G[u])
    assert min(height.values())==0 and max(height.values())==48
    print('width 14:',len(C),'D vertices',len(D),'potential range',min(height.values()),max(height.values()))

if __name__=='__main__':density()
