"""After a long gap, determine when clock 1 first realigns."""
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError('Keep assertions enabled.')


def update(w, left, right):
    f = (left,) + tuple(v == 0 for v in w) + (right,)
    return tuple(c - 1 if c else 1 + (f[i] ^ f[i+2]) for i, c in enumerate(w))


@lru_cache(None)
def move(s):
    words = {(0,) + s}
    for l in (1, 0, 0):
        words = {update(w, l, r) for w in words for r in (0, 1)}
    return {w[:-1] for w in words}


X = set(product(range(3), repeat=4))
for n in range(8):
    Y = {w for s in X for w in move(s)}
    assert Y <= X
    print('steps',n+1,'states',len(Y))
    X = Y
live = {(0,)+w for w in X}
hits = set()
for j in range(6):
    t = (1+j)%2
    aligned = {w for w in live if (w[0]+t)%2==0}
    if aligned:
        hits.add(j+2)
    live = {update(w,t,r) for w in live-aligned for r in (0,1)}
    print('offset',j+2,'new hits',len(aligned),'remaining next',len(live))
assert not live and hits == {3,5,7}

# Full half-line: the sign extension is the infinite uniform background.
cases = [(1153,1179,3),(9604,9631,5),(12277,12303,7),(116328,116351,11)]
x = 1
rows = []
for i in range(116365):
    rows.append(x & 15)
    l = (x<<1) | ((x>>1)&1)
    r = x>>1
    x = ~(l|x|r) | (x & (l^r))
for a,b,offset in cases:
    assert [i for i in range(a,b+1) if rows[i]&8] == [a,b]
    j = next(i for i in range(20) if ((rows[b+i+1]>>2)&1) == ((b+i+1)%2))
    assert j == offset
    print('tau',a,'sigma',b,'L',(b-a-1)//3,'first',j)
