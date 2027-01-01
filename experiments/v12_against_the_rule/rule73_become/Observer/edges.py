"""Difference coordinates on the invariant legal rows of Rule 73."""
from correspondence import rule
from itertools import product

def update(a,b,c,p):
    return int((a or b or c) and not(b and (a if p==0 else c)))

def overlay():
    for p in [0,1]:
        # positions i-1..i+2 at parity i%2=p
        for a,b,c,d in product((0,1),repeat=4):
            w=[a,b,c,d]
            if any(w[i]>w[j] for i in range(p,4,2) for j in (i-1,i+1) if 0<=j<4):continue
            assert rule(a,b,c)^rule(b,c,d)==update(a^b,b^c,c^d,p)
        num=sum(update(i//4,(i//2)%2,i%2,p)<<i for i in range(8))
        print('parity',p,'rule',num)

def candidates(m):
    # Periodic solutions of D^m x=0.  Period divides the next power of 2,
    # and at least two sites are used to preserve parity.
    n=1<<max(1,(m-1).bit_length())
    for w in product((0,1),repeat=n):
        if any(w[i]>min(w[i-1],w[(i+1)%n]) for i in range(1,n,2)):continue
        y=w
        for _ in range(m):y=tuple(a^b for a,b in zip(y,y[1:]+y[:1]))
        if not any(y):yield ''.join(map(str,w))
if __name__=='__main__':
    overlay()
    for m in (1,2,3,4):
        print('kernel on legal periodic rows',m,list(candidates(m)))
    assert set(candidates(3))=={'0000','1111','1010'}
    extra=set(candidates(4))-set(candidates(3))
    assert extra=={'1000','0010','1011','1110'}
    # In a row after one tick, O_i is the AND of adjacent white even sites.
    # Hence 101 on the odd sublattice is forbidden.
    viable={w for w in extra if '101' not in (w[1::2]*3)}
    assert viable=={'1000','0010'}
    print('extra possibilities after at least one tick',sorted(viable))
