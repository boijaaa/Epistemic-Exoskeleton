"""Finite-state verification for the five-step precursor to (001000)^n."""
from functools import lru_cache
if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")
A = (0, 0, 1, 0, 0, 0)
P = tuple(tuple(map(int, s)) for s in ('201001001021', '001021201001'))

def update(a, b, c):
    # a indicates a firing left neighbour. b,c are waiting times.
    return b - 1 if b else 1 + (a != (c == 0))

def row_step(row, odd):
    return tuple(update(odd if i == 0 else row[i-1] == 0, b, row[i+1])
                 for i, b in enumerate(row[:-1]))

@lru_cache(None)
def consume(state, z):
    # Each stage holds (left fired, pending trit or -1).
    out = []
    middle = None
    for j, (a, b) in enumerate(state):
        if b == -1:
            out.append((a, z))
            return tuple(out) + state[j+1:], middle, None
        out.append((b == 0, z))
        z = update(a, b, z)
        if j == 4:
            middle = z
    return tuple(out), middle, z

def edges(state, index):
    # index = number of symbols already consumed, modulo 12.
    for z in range(3):
        y, w, r = consume(state, z)
        if r is None or r == A[(index - 10) % 6]:
            yield y, (index+1) % 12, w

def verify():
    # Eliminate the first ten times explicitly, using the black seed.
    row = (0,)*16
    for t in range(10):
        if t % 2:
            assert row[:6] != A
        row = row_step(row, t % 2 == 1)
    start = tuple((j % 2 == 0, -1) for j in range(10))
    queue = [(start, 0, (0, 1))]
    seen = set(queue)
    bad = set()
    for state, i, allowed in queue:
        for y, j, w in edges(state, i):
            match = tuple(p for p in allowed if w is None or P[p][(i-5) % 12] == w)
            v = y, j, match
            if not match:
                bad.add((y, j))
            elif v not in seen:
                seen.add(v)
                queue.append(v)
    assert len(seen) == 6916 and len(bad) == 8001
    print("states retaining a phase", len(seen))
    for k in range(9):
        print("additional inputs", k, "states", len(bad))
        assert bool(bad) == (k < 8)
        bad = {(y, j) for state, i in bad for y, j, _ in edges(state, i)}
    # Sufficiency in the opposite direction, with a five-clock margin.
    for p in P:
        row = p*2
        for t in range(5):
            row = row_step(row, t % 2 == 1)
        assert row == (A*4)[:19]
        print("period", ''.join(map(str, p)), "maps to", ''.join(map(str, row[:12])))

if __name__ == '__main__':
    verify()
