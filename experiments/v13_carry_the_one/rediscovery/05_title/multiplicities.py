"""Independent check of the restriction on rows of five disjoint pairs."""
from itertools import combinations
from functools import lru_cache

def match(vertices):
    if not vertices:
        yield frozenset()
        return
    u=min(vertices)
    for v in vertices-{u}:
        for m in match(vertices-{u,v}):
            yield m|{(u,v)}
V=set(range(10))
def cycle(a,b):
    if a&b:return False
    s={0}
    for i in range(10):s|={v for x in a|b if s.intersection(x) for v in x}
    return len(s)==10
@lru_cache(None)
def dec(g):
    if not g:return 1
    u,v=min(g)
    def complete(left,rem):
        if not left:
            return dec(rem)
        a=min(left)
        value=0
        for b in left-{a}:
            if (a,b) in rem:
                value+=complete(left-{a,b},rem-{(a,b)})
        return value
    return complete(V-{u,v},g-{(u,v)})
if __name__=='__main__':
    first=frozenset([(0,1),(2,3),(4,5),(6,7),(8,9)])
    second=frozenset([(1,2),(3,4),(5,6),(7,8),(0,9)])
    M=list(match(V))
    B=[x for x in M if cycle(first,x)]
    C=[x for x in B if cycle(second,x)]
    D=[x for x in C if dec(first|second|x)==1]
    E=[(x,y) for x,y in combinations(D,2) if cycle(x,y) and dec(first|second|x|y)==1]
    print('all, second, candidates, triples, fourth pairs:',len(M),len(B),len(C),len(D),len(E))
    assert [len(g) for g in [M,B,C,D,E]]==[945,384,148,55,0]
    from collections import Counter
    distribution=Counter(dec(first|second|x|y) for x,y in combinations(D,2) if cycle(x,y))
    assert distribution=={4:90,8:115,10:70,12:100,14:130}
    print('505 pairs:',sorted(distribution.items()))
    F=[(x,y) for x,y in combinations(D,2) if cycle(x,y) and dec(first|x|y)==1 and dec(second|x|y)==1]
    print('All three-way unions uniquely decomposable:',len(F),'of which four uniquely decomposable:',sum(dec(first|second|x|y)==1 for x,y in F))
    assert Counter(dec(first|second|x|y) for x,y in F)=={4:90,14:30}
    print('On the 120 pairs:',sorted(Counter(dec(first|second|x|y) for x,y in F).items()))
    G=[(x,y) for x,y in combinations(C,2) if cycle(x,y)]
    print("All pairs from 148, including non-unique triples",len(G))
    assert not any(dec(first|second|x|y)==1 for x,y in G)
