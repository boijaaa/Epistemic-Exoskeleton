"""Check the three-step local proof in outgoing coordinates.
For any starting J_j(t+3j), the suffix X follows the two simultaneous 0s.
Let m count its initial literal 10 pairs, with q the next pair (q != 10).
Number of additional rightward transfers is at least m, and equals m iff q!=12.
There is no assumption about where the black seed is in this local result.
"""
from itertools import product
from collections import defaultdict
if not __debug__:raise RuntimeError('Use Python with assertions enabled')
def step(w):
    return tuple(y-1 if y else 1+((x==0)^(z==0)) for x,y,z in zip(w,w[1:],w[2:]))
def third(w):
    for _ in range(3):w=step(w)
    return w
def digits(w):
    return ''.join(map(str,w))
pairs=list(product(range(3),repeat=2))
# For the next transfer, input indices 0 and 1 are 0,0, and 2,3 are x,y.
# Arbitrary padding of 3 on both sides covers every dependency.
arrive=defaultdict(set)
for q in pairs:
    for ext in product(range(3),repeat=6):
        v=third(ext[:3]+(0,0)+q+ext[3:])
        arrive[digits(q)].add(v[1:3]==(0,0))
    assert arrive[digits(q)]=={digits(q) in ('10','12')}
print('next transfer iff first pair is 10 or 12')
# Each pair after the first, with known predecessor 10:
# sites 0,1,2,3 are 1,0,x,y. New sites 1,2 become the pair one slot earlier.
out=defaultdict(set)
for q in pairs:
    for ext in product(range(3),repeat=6):
        v=third(ext[:3]+(1,0)+q+ext[3:])
        out[digits(q)].add(digits(v[1:3]))
    if digits(q) in ('10','12'):
        assert out[digits(q)]=={'10'}
    else:
        assert out[digits(q)].isdisjoint({'10','12'})
    print('10',digits(q),'->',sorted(out[digits(q)]))
# Sample arbitrary rows with center 0 alternating forever. At T=0 the center
# fires (a virtual odd absolute time). This is not the black-seed orbit.
example='00121200011102200101102'
v=tuple(map(int,example))+40*(0,)
for dt in range(34):
    if dt%3==0:
        j=dt//3
        if j<=11: assert v[j:j+2]==(0,0)
        if dt==6:
            assert digits(v[4:22])=='10'*8+'12'
        print('step',dt,'edge',j,'row',digits(v[:22]))
    v=(1-v[0],)+step(v)
print('bounds verified locally. The arbitrary example reaches at least 11, versus literal prediction 10.')
