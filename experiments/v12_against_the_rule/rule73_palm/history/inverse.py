"""Backward constraint for the next (2,1). Exact initial history on short examples."""
from itertools import product
YES={"110","112","201","202","211","220","221","222"}
def bit(v):return "".join(map(str,v))
def step(a):return [1-a[0]]+[b-1 if b else 1+((l==0)^(r==0)) for l,b,r in zip(a,a[1:],a[2:])]
if not __debug__:raise RuntimeError("Assertions required")
# At a fixed even time, take all 3^5 possible c1..5 and all binary inputs f6.
r=set(product(range(3),repeat=5))
for h in range(5):
    if h%2==0:
        z={bit(a[2:]) for a in r if a[:2]==(0,0)}
        print('past',h,'states',len(r),'triples',len(z),'accepted',*sorted(z&YES))
    if h<4:
        r={tuple(step([1-h%2,*a,b])[1:]) for a in r for b in (0,1)}
assert z&YES=={'110','211','220','221'}
# All surviving triples have a true seed history. The unconstrained far
# boundary is outside every light cone used below.
x=[1]+[0]*1020
seen={}
for t in range(1005):
    if t%2==0 and x[1:3]==[0,0]:seen.setdefault(bit(x[3:6]),t)
    x=step(x)
assert set(seen)==z
print('first real witnesses through 1004',sorted(seen.items()))
assert seen['110']==1004 and seen['111']==16
