"""Independent audit using packed 16-bit truth tables. First input is 0000."""
from itertools import combinations, product
from operator import and_, or_, xor
import numpy as np


def enumerate_rows(far):
    xs = (0x00ff, 0x0f0f, 0x3333, 0x5555)
    gates = (and_, or_)
    for a, b in combinations(range(4), 2):
        for c, d in combinations(range(4 if far else 5), 2):
            if far and (a, b) == (c, d):
                continue
            for first, second, last in product((xor,) if far else gates, gates, gates):
                p = first(xs[a], xs[b])
                p_inv = 65535 ^ p
                z, w = xs + (p,), xs + (p_inv,)
                q = second(z[c], z[d])
                y = last(p, q)
                flip_p = last(p_inv, second(w[c], w[d]))
                flip_q = last(p, 65535 ^ q)
                change = (y ^ flip_p) | (y ^ flip_q)
                yield tuple(map(int, f'{y:016b}{change:016b}'))


def monotone(row):
    return all(row[x] <= row[x | mask] for x in range(16) for mask in (1, 2, 4, 8))


def check(near, far):
    """Check raw 0/1 tables in sorted order. Return the far nonmonotonicity mask."""
    n, f = [list(enumerate_rows(mode)) for mode in (False, True)]
    assert (len(n), len(set(n)), len(f), len(set(f))) == (480, 264, 120, 120)
    assert set(n).isdisjoint(f) and all(map(monotone, n))
    assert len({x[:16] for x in n} & {x[:16] for x in f}) == 4
    hard = [r for r in f if not monotone(r)]
    assert len(hard) == 96
    np.testing.assert_array_equal(near, sorted(set(n)))
    target = f if len(far) == 120 else hard
    np.testing.assert_array_equal(far, sorted(target))
    return np.array([not monotone(row) for row in far])


if __name__ == '__main__':
    near, far = [np.array(sorted(set(enumerate_rows(mode)))) for mode in (False, True)]
    mask = check(near, far)
    assert check(near, far[mask]).all()
    print(f"near={len(near)}, far={len(far)}, non-monotone={mask.sum()}, shared 32-bit rows=0")
