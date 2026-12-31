"""Information passed across a collapsing alignment in Rule 73."""
from itertools import product, combinations
from functools import lru_cache
from array import array
import sys

if not __debug__:
    raise RuntimeError('Keep assertions enabled')

P = ['0010','2200','0220','1022','0021','2201','0212','1010']
tails = ['12','12','0','0','12','01','01','12']


def text(w):
    return ''.join(map(str,w))


def phase(w):
    return P.index(text(w[:4]))


def tick(w, l, r):
    f = (l,) + tuple(x==0 for x in w) + (r,)
    return tuple(c-1 if c else 1+(f[i]^f[i+2]) for i,c in enumerate(w))


@lru_cache(None)
def move(w):
    X = {(0,)+w}
    for l in (1,0,0):
        X = {tick(v,l,r) for v in X for r in (0,1)}
    return {v[:-1] for v in X}


def front(width):
    X = set(product(range(3), repeat=width))
    sizes = [len(X)]
    for _ in range(20):
        Y = {v for w in X for v in move(w)}
        assert Y <= X
        X = Y
        sizes.append(len(X))
    print('width',width,'counts',*sizes)
    return X


def next_states(X,t):
    return {tick(w,1-t%2,r) for w in X for r in (0,1)}


def output(w, steps):
    X = {(0,)+w}
    bits = []
    for t in range(steps):
        b, = {v[:2]==(0,0) for v in X}
        bits.append(str(int(b)))
        X = next_states(X,t)
    return ''.join(bits)


def decode(b):
    j = 7 if b[0]+b[5]=='10' else 8
    return b[0]+b[5]+b[j]


K = front(5)
assert sorted(map(text,K))==sorted(p+d for p,ts in zip(P,tails) for d in ts)
assert {v for w in K for v in move(w)} == K
assert all((phase(w)+1)%8==phase(v) for w in K for v in move(w))
assert sorted(map(text,move((0,2,2,0))))==['1021','1022']
rows = []
for p in range(8):
    w = tuple(map(int,P[p]))
    b = output(w,9)
    rows.append(b)
    u, = {output(v,11) for v in K if phase(v)==p}
    assert u.startswith(b)
    print('phase',p,P[p],tails[p],b,decode(b),'through+13',u)
assert len(set(map(decode,rows)))==8
for n in range(1,5):
    tests=[tuple(i+3 for i in A) for A in combinations(range(9),n)
           if len({tuple(b[i] for i in A) for b in rows})==8]
    print('fixed',n,tests)
    assert tests==([(3,8,10,11)] if n==4 else [])

Z = front(9)
assert {w[:5] for w in Z}<=K
for p in range(8):
    X = {(0,)+w for w in Z if phase(w)==p}
    assert X
    for t in range(24):
        goal = tuple(map(int,'2000212000' if t%2 else '0212000212'))
        if goal in X:
            break
        X = next_states(X,t)
    else:
        raise AssertionError()
    assert t==[18,17,16,23,20,13,13,11][p]
    print('phase',p,'delay lower bound',t)

if len(sys.argv)>1:
    F = array('Q')
    with open(sys.argv[1], 'rb') as fp:
        F.fromfile(fp,629001)
    def c(t,j):
        return 0 if (F[t]>>j)&1 else 2-((F[t+1]>>j)&1)
    def black(t):
        return int(F[t-1]&6==6)
    for p,tau in enumerate([314874,628374,333224,161346,45706,46498,498212,67128]):
        sigma=tau+27
        assert black(tau) and black(sigma) and not any(map(black,range(tau+1,sigma)))
        prep=''.join(str(c(tau+2,i)) for i in range(1,9))
        assert prep=='20002120'
        chain=[]
        for i in range(6,-1,-1):
            t=sigma+2-3*i
            assert c(t,i)==c(t,i+1)==0
            w=tuple(c(t,j) for j in range(i+2,i+7))
            assert w in K and (phase(w)+i)%8==p
            chain.append(phase(w))
        b=''.join(str(black(sigma+j)) for j in range(3,12))
        assert b==rows[p]
        print('actual',p,tau,sigma,prep,text(chain),b,decode(b))
