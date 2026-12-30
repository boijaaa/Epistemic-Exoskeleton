"""Mechanism check, NOT a model or a pixel test.
Select previously unused edges at random until stuck. No preference for returning.
K4 and Q3 are already present at v0.11. Q4 is supplied as an interpretation of the image.
Compare full-edge closed walks as outcomes only. Reuses the same starts in vertex-transitive graphs.
"""
import random,json,math
from collections import Counter
def graph(shape):
    if shape=='v11_union': return [[j for j in range(8) if (i^j).bit_count() in [1,2]] for i in range(8)]
    if shape=='K4': return [[j for j in range(4) if j!=i] for i in range(4)]
    n=int(shape[1:])
    return [[i^(1<<j) for j in range(n)] for i in range(1<<n)]
def experiment(shape,n=50000,seed=311):
    rng=random.Random(seed)
    adj=graph(shape)
    ne=sum(map(len,adj))//2
    stats=Counter(); witness=None
    for _ in range(n):
        left=[v[:] for v in adj]
        x=0
        path=[x]
        while left[x]:
            y=rng.choice(left[x])
            left[x].remove(y)
            left[y].remove(x)
            x=y
            path.append(x)
        assert len({tuple(sorted(t)) for t in zip(path,path[1:])})==len(path)-1
        stats['returned']+=int(x==0)
        stats['all']+=int(len(path)==ne+1)
        if x==0 and len(path)==ne+1:
            stats['all_closed']+=1
            if witness is None:witness=path
    return dict(shape=shape,trials=n,edges=ne,seed=seed,closed_full=stats['all_closed'],closed_partial_or_full=stats['returned'],full=stats['all'],example=witness)
if __name__=='__main__':
    print(json.dumps([experiment(s) for s in ['K4','Q3','Q4','Q2','Q5','v11_union']],indent=2))
