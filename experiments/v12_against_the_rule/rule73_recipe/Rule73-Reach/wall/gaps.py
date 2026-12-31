"""Projection of a diagonal double firing onto the next gap."""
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


def gaps(X):
    live = {(0,) + s for s in X}
    seen = set()
    for j in range(8):
        if any(w[0] == w[1] == 0 for w in live):
            seen.add(j+3)
        live = {update(w, 1-j%2, r) for w in live if w[0] or w[1] for r in (0, 1)}
    return sorted(seen), len(live)


X = set(product(range(3), repeat=5))
for n in range(10):
    g, live = gaps(X)
    print(n, len(X), g, live)
    if n == 5:
        assert g == [3, 6, 8, 10] and live == 0
    if n == 9:
        assert g == [3, 6, 8] and live == 0
    Y = {w for x in X for w in move(x)}
    assert Y <= X
    X = Y
