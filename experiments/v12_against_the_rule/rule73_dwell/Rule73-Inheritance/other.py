"""Counts for other necessary wall periods. Cutoffs retain every inconclusive case."""
from pathlib import Path
from periodic import words
def rows(name):
    v=[s.split()for s in Path(name).read_text().splitlines()]
    z={w:(int(d),int(c))for w,d,c in v}
    assert len(z)==len(v)
    return z
extra=rows('extra.out')
assert set(extra)=={w for q in [76,80,84,88]for w,(d,c)in rows(str(q)+'.out').items()if d<0}
for q in [72,76,80,84,88]:
    base=rows(str(q)+'.out')
    assert list(base)==[s*(q//k)for k in range(1,q+1)if q%k==0 for s in words(k)]
    B=rows('hard72.out')if q==72 else extra
    A={w:B.get(w,v)for w,v in base.items()}
    print('q',q,'words',len(A),'not excluded',sum(d<0 for d,c in A.values()),'last excluded width',max(d for d,c in A.values()),flush=True)
