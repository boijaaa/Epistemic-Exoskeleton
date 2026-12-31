"""Read the output of replay.cpp from standard input."""
import sys
if not __debug__:raise RuntimeError
P,Q=int('001000'*2,3),int('211120'*2,3)
R,U=int('000001000000'*2,2),int('011111111100'*2,2)
def pack(x):return sum(1<<k for k in range(8) if x>>(21-3*k)&1)
sets=[{}, {}, {}, {}]
yes={}
def ins(j,a,t):
    if a.bit_count()<=4:sets[j].setdefault(a,t)
for l in sys.stdin:
    t,w,z,k=map(int,l.split())
    x=pack(z)|pack(k)<<8
    if w in (P,Q):
        assert z==(R if w==P else U)
        assert x==yes.setdefault(w,x)
    else:
        ins(0,z^R,t);ins(1,z^U,t)
        ins(2,x^56610,t);ins(3,x^34935,t)
assert yes=={P:56610,Q:34935}
def solve(H):
    if not H:return {0}
    z=min(H,key=int.bit_count);assert z
    S=set()
    for k in range(z.bit_length()):
        b=1<<k
        if z&b:S.update(b|r for r in solve([a for a in H if not a&b]))
    lo=min(map(int.bit_count,S))
    return {x for x in S if x.bit_count()==lo}
solutions=[]
for J,want in [((0,),12),((1,),8),((0,1),16),((2,),8),((3,),8),((2,3),12)]:
    F=set().union(*(set(sets[j]) for j in J))
    H={a for a in F if not any(b!=a and a&b==b for b in F)}
    sol=solve(H)
    assert min(map(int.bit_count,sol))==want
    solutions.append(sol)
    print('families',J,'lower bound',want)
# No first distinguishing query can belong to both optimal positive paths.
assert not any(a&b&(yes[P]^yes[Q]) for a in solutions[3] for b in solutions[4])
print('adaptive, two rows, joint: at least 9')
