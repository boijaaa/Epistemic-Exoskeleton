"""Rule 73: check departure from eleven aligned odd clocks.
Python 3.10 or later, standard library only."""
from itertools import product


def step(a, center, exterior):
    b = (center,) + a + (exterior,)
    return tuple(v-1 if v else 1+((b[i-1]==0)^(b[i+1]==0))
                 for i,v in enumerate(a,1))


def advance(a):
    for r,s in product((0,1), repeat=2):
        yield step(step(a,1,r),0,s)


def main():
    root = (1,)*11
    first = set(advance(root))-{root}
    assert first == {(1,)*10+(2,)}
    S = first
    sizes = []
    for j in range(1,21):
        fires = sum(a[0]==0 for a in S)
        if j==16: assert all(a[1]==0 for a in S)
        print(j, len(S), fires)
        sizes.append(len(S))
        assert fires == (len(S) if j in (12,16,19) else 0)
        S = {b for a in S for b in advance(a) if a[0] or b[0]}
    assert sizes == [1,1,2,4,7,11,15,23,36,53,78,112,74,107,162,239,
                     366,553,842,0]
    # The two outside clocks remain in the period-3 paired domain for q=0..6.
    for q in range(7):
        s=2*q-8
        wait=lambda z:next(u for u in (0,1,2) if (z+2*u)%6 in (0,5))
        assert s+2<=6 and wait(s)==wait(s-7)
        assert wait(s)==(1-q)%3


if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    main()
