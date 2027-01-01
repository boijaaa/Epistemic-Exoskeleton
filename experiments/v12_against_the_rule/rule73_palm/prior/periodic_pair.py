"""Finite certificates for a pair of eventually periodic clocks. Python 3.10+."""
from itertools import product


def clock_words(q):
    words=[]
    for a in product((0,1),repeat=q):
        b=a*3
        if all(b[t]+b[t+1]<=1 and sum(b[t:t+3])>=1 for t in range(q)):
            words.append(a)
    return words


def scc(edges,n):
    adj=[[] for _ in range(n)]
    rev=[[] for _ in range(n)]
    for u,v,_ in edges:
        adj[u].append(v)
        rev[v].append(u)
    seen=set()
    order=[]
    for u in range(n):
        if u in seen:continue
        stack=[u]
        seen.add(u)
        while stack:
            v=stack[-1]
            if not adj[v]:
                order.append(stack.pop())
            else:
                w=adj[v].pop()
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
    comp=[-1]*n
    for u in reversed(order):
        if comp[u]>=0:continue
        comp[u]=u
        stack=[u]
        while stack:
            v=stack.pop()
            for w in rev[v]:
                if comp[w]<0:
                    comp[w]=u
                    stack.append(w)
    return comp


def extend(l,x,limit=45,cap=20000):
    q=len(x)
    nodes=[(t,-1,x[t]) for t in range(q)]
    edges=[(t,(t+1)%q, l[t]^(1-x[(t+2)%q]) if x[t] else 2) for t in range(q)]
    for depth in range(1,limit+1):
        E=[]
        for u,v,w in edges:
            if w!=1:
                E.extend([(3*u+1,3*v,2),(3*u+2,3*v+1,2)])
            if w!=0:
                f=nodes[u][2]
                E.extend([(3*u,3*v+1,f),(3*u,3*v+2,1-f)])
        comp=scc(E,3*len(nodes))
        E=[(u,v,w) for u,v,w in E if comp[u]==comp[v]]
        if not E:return depth,'empty'
        ids={u:j for j,u in enumerate(sorted({u for u,v,w in E}))}
        new=[]
        forced={}
        consistent=True
        for u in ids:
            t,first,_=nodes[u//3]
            y=int(u%3==0)
            if first<0:first=y
            new.append((t,first,y))
            if forced.setdefault((comp[u],t),first)!=first:consistent=False
        if consistent:return depth,'forced'
        if len(ids)>cap:break
        nodes=new
        edges=[(ids[u],ids[v],w) for u,v,w in E]
    return depth,'open'


def analyze(q):
    W=clock_words(q)
    cases=[]
    for x in W:
        if any(x[k:]+x[:k] < x for k in range(1,q)):continue
        for mask in sorted({tuple(a&b for a,b in zip(y,x)) for y in W}):
            depth,status=extend(mask,x)
            cases.append((mask,x,depth,status))
    return W,cases


if __name__=='__main__':
    if not __debug__: raise ValueError('Do not use python -O')
    print('q words cases empty forced open depth_of_closed_cases')
    for q in range(2,14):
        W,cases=analyze(q)
        c=[sum(a[3]==s for a in cases) for s in ('empty','forced','open')]
        print(q,len(W),len(cases),*c,max(a[2] for a in cases if a[3]!='open'),flush=True)
        if q in (2,3,4,5,6,7,9,10,11):assert c[2]==0
