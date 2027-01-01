"""Finite checks for the local R, X, L lemma. Python 3.10+, standard library.
Coordinates name four clocks A,B,C,D from left to right.
The two outside inputs are unconstrained. The proof for arbitrarily late
switching uses the 3-step table inductively and the perpetual AB hypothesis.
"""
from itertools import product

def words(n):
    # Every length-three window has a ring, and adjacent times cannot both ring.
    for x in product((0, 1), repeat=n):
        if all(not(x[i] and x[i+1]) for i in range(n-1)) and all(
                any(x[i:i+3]) for i in range(n-2)):
            yield x

def law(left, mid, right):
    # A ring at t returns at t+2 iff its two neighbors agree at t.
    return all(not mid[t] or mid[t+2] == (left[t] == right[t])
               for t in range(len(mid)-2))

def startup(kind):
    # t = -3,...,6 with AB settled at 0. Previous firings are given.
    t = range(-3,7)
    w = list(words(len(t)))
    pa, pb = {'R':(-2,-3),'X':(-2,-2)}[kind]
    def matches(x,p):
        return x[3:] == (1,0,0,1,0,0,1) and x[3+p]
    samples=0
    for a,b in product(w, repeat=2):
        if not matches(a,pa) or not matches(b,pb):
            continue
        for c in w:
            if not law(a,b,c):
                continue
            for d in w:
                if not law(b,c,d):
                    continue
                samples += 1
                if kind=='R':
                    assert c[0] and d[0] and c[2] and d[2] and c[5]
                else:
                    assert c[1] and not d[1] and c[4] and d[4] and d[2]
    assert samples
    print(kind,'local windows:',samples)

def future():
    # Start at a nonnegative time congruent to 1 or 2 (mod 3), when C rings.
    # C cannot ring at multiples of 3. B rings exactly at multiples of 3.
    for phase in (1,2):
        b=tuple(int((phase+t)%3==0) for t in range(4))
        out=set()
        for c,d in product(words(4),repeat=2):
            if not c[0] or any(u and v for u,v in zip(b,c)) or not law(b,c,d):
                continue
            gap=c.index(1,1)
            out.add((gap,d[0],(phase+gap)%3))
        assert out==({(3,1,1)} if phase==1 else {(3,1,2),(2,0,1)})
        print('phase',phase,'(gap, D at start, target phase):',sorted(out))
    # When C changes from 2 to 1 via a 2-gap, D was absent at the start
    # and is present at the end (phase 1), forcing its preceding gap to be 3.
    assert all(d[0] for d in words(4) if not d[1] and d[3])
    # A pair meeting at t and every third time thereafter is settled at t
    # exactly when both clocks did not also ring together at t-3.

if __name__=='__main__':
    startup('R')
    startup('X')
    future()

def run_marks(n):
    # Mark 1 = previous ring -2, 0 = previous ring -3.
    # At an interior clock, the neighbors are both present or both absent
    # at the earlier ring iff its mark is 1. At either outside endpoint,
    # the exterior neighbor rings at -2, hence not at -3.
    output=[]
    for w in product((0,1),repeat=n):
        if w[0]!=w[1] or w[-1]!=w[-2]:
            continue
        if all(w[i]==(w[i-1]==w[i+1]) for i in range(1,n-1)):
            output.append(''.join('UV'[1-b] for b in w))
    return output

if __name__=='__main__':
    for n in (6,10,14):
        marks=run_marks(n)
        if n<14: assert marks==['U'*n]
        print('allowed marks on',n,'clocks:',marks)
