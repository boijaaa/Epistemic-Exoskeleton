"""For a five-point subset, count the rows containing at least one block inside it."""
from itertools import combinations
from collections import Counter
from pathlib import Path
root=Path(__file__).resolve().parent
points='0123456789AB'
masks=[sum(1<<x for x in t) for t in combinations(range(12),5)]
index={v:i for i,v in enumerate(masks)}
def inside(B):
    w=sum(1<<points.index(x) for x in B)
    return sum(1<<i for i,v in enumerate(masks) if w&v==w)
from functools import lru_cache
inside=lru_cache(None)(inside)
def hits(row):
    m=0
    for b in row:m|=inside(b)
    return m
systems=[]
for name in ['baseline','new']:
    systems+=(root.parent/'closure'/(name+'.txt')).read_text().strip().split('\n\n')
S=Counter();T=Counter();E=Counter();N=Counter();x=Counter()
for h,chunk in zip(systems,(root/'rows.txt').read_text().split('#')[1:]):
    H=[r.split() for r in h.splitlines()[1:]]
    d=[(1<<792)-1]+[0]*7
    for row in H:
        z=hits(row)
        for k in range(7,0,-1):
            d[k]=(d[k]&~z)|(d[k-1]&z)
        d[0]&=~z
    least=next(i for i,v in enumerate(d) if v)
    S[least]+=1
    T[d[2].bit_count()]+=1
    R=[r.split() for r in chunk.splitlines()[1:]]
    E[least]+=len(R)
    for row in R:
        N[least,(d[2]&hits(row)).bit_count()]+=1
    x[least,bool(R)]+=1
print('minimum rows',sorted(S.items()))
print('number of 5-sets with exactly two rows',sorted(T.items()))
print('extensions by minimum',sorted(E.items()))
print('minimum, number of 2-hit sets containing a block of the extension',sorted(N.items()))
print('minimum, exists extension',sorted(x.items()))
assert len(systems)==sum(S.values())==4571 and sum(E.values())==50467
