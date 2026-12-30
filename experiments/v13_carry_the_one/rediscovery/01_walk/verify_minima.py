"""A separate prefix-tree check: count consistent partial output/next-state tables."""
from collections import Counter
from itertools import product
import json
from functools import lru_cache
@lru_cache(None)
def count(xs):
    if not xs: return [((-1,)*6,0)]
    d=xs[-1]
    y=(2*d+(2*sum(p*3**j for j,p in enumerate(xs[:-1]))//3**(len(xs)-1)))%3
    res=[]
    for t,r in count(xs[:-1]):
        ix=d*2+r
        for next_r in (0,1):
            code=2*y+next_r
            if t[ix]>=0 and t[ix]!=code: continue
            res.append((t[:ix]+(code,)+t[ix+1:],next_r))
    return res
def verify():
    entries=json.load(open('minima.json'))['solutions']
    found=set()
    for n in range(1,10):
        for xs in product(range(3),repeat=n):
            possibilities=count(xs)
            assert len(possibilities)>0
            if len(possibilities)==1 and -1 not in possibilities[0][0]:
                found.add(''.join(map(str,xs[::-1])))
    assert found==set(s['input'] for s in entries)
    both=set(s['input'][1:] for s in entries if s['kind']=='open') & set(s['input'][1:] for s in entries if s['kind']=='closed')
    print('Independently confirmed:',len(found),'shortest words,',len(both),'common 8-digit suffixes with both open and closed examples')
if __name__=='__main__': verify()
