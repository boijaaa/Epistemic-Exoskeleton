"""Forced continuation when an even f1 firing follows 24 steps without one."""
from itertools import product


def successors(p,w):
    """p is the parity of t, hence f0. The last neighbor is free."""
    for b in range(1+(w[-1]==0)):
        f=(p,)+tuple(a==0 for a in w)+(b,)
        yield tuple(a-1 if a else 1+(f[i]^f[i+2]) for i,a in enumerate(w))


def main():
    S=set(product(range(3),repeat=11))
    for d in range(-24,0):
        S={v for w in S if d%2 or w[0] for v in successors(d%2,w)}
    S={w for w in S if w[:2]==(0,0)}
    assert len(S)==45
    expected="11 00 00 11 00 10 01 00 11 00 01 10 00 01 10".split()
    for d,pattern in enumerate(expected):
        pairs={''.join(str(int(y==0)) for y in w[:2]) for w in S}
        assert pairs=={pattern}
        print(d,len(S),pattern)
        S={v for w in S for v in successors(d%2,w)}


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run without -O")
    main()
