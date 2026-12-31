"""All 15 partitions of four sites. Each component reveals its differences.
One extra query fixes the absolute minimum in a component. Standard library only."""
from itertools import product,combinations
from collections import defaultdict,Counter
import json

def partitions(s):
    if not s:
        yield ()
        return
    a,*tail = s
    for P in partitions(tail):
        yield ((a,),)+P
        for i,g in enumerate(P):
            yield P[:i]+((a,)+g,)+P[i+1:]

def coords(P,x):
    m = tuple(min(x[i] for i in g) for g in P)
    rel = tuple(x[i]-a for g,a in zip(P,m) for i in g)
    weights = tuple(len(g)*a for g,a in zip(P,m))
    return rel,m,weights

X=list(product(range(4),repeat=4))
counts=Counter()
hits=Counter()
comparisons=Counter()
ps=list(partitions(range(4)))
assert len(set(ps))==len(ps)==15
for P in ps:
    C={x:coords(P,x) for x in X}
    answers={x:[None]*13 for x in X}
    for k in range(len(P)+1):
        for S in combinations(range(len(P)),k):
            groups=defaultdict(list)
            for x,(rel,m,_) in C.items():
                groups[(rel,tuple(m[i] for i in S))].append(x)
            for xs in groups.values():
                smallest=min(map(sum,xs))
                counts['views']+=1
                for x in xs:
                    rel,m,w=C[x]
                    assert smallest==sum(rel)+sum(w[i] for i in S)
                    for d in range(1,smallest+1):
                        if answers[x][d] is None:
                            answers[x][d]=k
    for x,(rel,m,w) in C.items():
        for d in range(1,13):
            best=next((k for k in range(len(P)+1) if sum(rel)+sum(sorted(w,reverse=True)[:k])>=d),None)
            assert best==answers[x][d]
            counts['cases']+=1
            if sum(x)<d:
                assert best is None
                counts['no']+=1
            else:
                hits[best]+=1
                raw=next(k for k in range(5) if sum(sorted(x,reverse=True)[:k])>=d)
                assert best<=raw
                comparisons['strictly_less' if best<raw else 'equal']+=1
                counts['yes']+=1
ex=(3,2,1,1)
P=((0,1),(2,3))
assert coords(P,ex)==((1,0,0,0),(2,1),(4,2))
print(json.dumps(dict(partitions=len(ps),counts=counts,minimum=hits,vs_isolated=comparisons),indent=2,sort_keys=True))
