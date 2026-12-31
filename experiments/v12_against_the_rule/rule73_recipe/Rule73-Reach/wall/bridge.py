"""Finite certificates for constraints across a missing block of clocks."""
from collections import defaultdict
from itertools import product

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def summary(w, mode):
    if mode == 'counts':
        return tuple(w[k::2].count(v) for k in range(2) for v in (0, 1))
    return tuple(sum(w[k::2]) for k in range(2))


def step(w, left, right):
    f = (left,) + tuple(int(v == 0) for v in w) + (right,)
    return tuple(v - 1 if v else 1 + (f[i] ^ f[i+2]) for i, v in enumerate(w))


def kernel(width, mode):
    graph = defaultdict(lambda: defaultdict(set))
    words = list(product(range(3), repeat=width))
    for w in words:
        s = summary(w, mode)
        for l, r in product(range(2), repeat=2):
            out = step(w, l, r)
            graph[s][l, r, w[0] == 0, w[-1] == 0].add(summary(out, mode))
    S = set(graph)
    counts = [len(S)]
    while True:
        new = {s for s in S if len(graph[s]) == 16 and
               all(opts & S for opts in graph[s].values())}
        if S == new:
            break
        S = new
        counts.append(len(S))
    print(mode, width, 'closure', counts)
    if not S:
        return
    avoid = {w for w in words if summary(w, mode) not in S}
    g = {w: {step(w, l, r) for l, r in product(range(2), repeat=2)} & avoid for w in avoid}
    print('avoid', len(g))
    for _ in range(len(g) + 1):
        incoming = {v for vs in g.values() for v in vs}
        keep = {w for w in incoming if g[w]}
        if len(keep) == len(g):
            break
        g = {w: g[w] & keep for w in keep}
    print('recurrent graph', len(g))
    assert len(g) == (16 if mode == 'counts' else 2)
    assert all(len(v) == 1 for v in g.values())
    while g:
        start = min(g)
        w = start
        cycle = []
        while True:
            cycle.append(w)
            w, = g.pop(w)
            if w == start:
                break
        print('cycle', ' '.join(''.join(map(str, word)) for word in cycle))
        assert all(word[:-4] == word[4:] for word in cycle)
        seq = [tuple(row[j] == 0 for row in cycle) for j in range(width)]
        def period(word):
            for p in (2, 3):
                if word == word[p:] + word[:p] and sum(word[:p]) == 1:
                    return p
            raise ValueError(word)
        periods = [period(v) for v in seq]
        assert all(5 == a+b or a == b == 2 for a,b in zip(periods, periods[1:]))
        assert all(seq[j] == seq[j+2] for j,p in enumerate(periods[:-2])
                   if periods[j+1] == 2)
        assert all(seq[j] != seq[j+2] for j,p in enumerate(periods[:-2])
                   if periods[j+1] == 3)


    return S

if __name__ == "__main__":
    for mode, limit in [('sums', 6), ('counts', 10)]:
        for n in range(2, limit+1):
            kernel(n, mode)
