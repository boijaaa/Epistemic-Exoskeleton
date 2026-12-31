"""Two more consecutive intervals after a long gap."""
from itertools import product

if not __debug__:
    raise RuntimeError('Keep assertions enabled.')


def update(w, left, right):
    f = (left,) + tuple(v == 0 for v in w) + (right,)
    return tuple(c - 1 if c else 1 + (f[i] ^ f[i+2]) for i, c in enumerate(w))


def move(s):
    words = {(0,) + s}
    for l in (1, 0, 0):
        words = {update(w, l, r) for w in words for r in (0, 1)}
    return {w[:-1] for w in words}


def gaps(X):
    live = {((0,) + s, ()) for s in X}
    seen = set()
    for j in range(14):
        new = set()
        for w, hits in live:
            if w[0] == w[1] == 0:
                if hits:
                    seen.add((hits[0], j+3-hits[0]))
                    continue
                hits = (j+3,)
            for r in (0, 1):
                new.add((update(w, 1-j%2, r), hits))
        live = new
    assert not live
    return seen


X = set(product(range(3), repeat=8))
for n in range(14):
    if n in (9, 13):
        g = gaps(X)
        print(n, len(X), sorted(g))
        assert g == {(3, 2), (3, 5), (6, 3), (8, 3), (8, 6)} | ({(8, 8)} if n == 9 else set())
    Y = {w for x in X for w in move(x)}
    assert Y <= X
    X = Y
