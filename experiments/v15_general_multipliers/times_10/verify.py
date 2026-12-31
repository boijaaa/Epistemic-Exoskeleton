"""Exact check of the 154-digit, answer-only base-10 times-10 witness."""
from collections import defaultdict

# Conventional order. Both initial zeros are part of the question.
QUESTION = (
    "00892714974266228553464079113913881107880586069318733721486545472084157779522"
    "51751831929901761282162373269753563360389643499404667442455059009306802985870"
)


def groups(word):
    # The carry after d is exactly d for this multiplier.
    inputs = list(map(int, word[::-1]))
    states = [0] + inputs[:-1]
    scenes = list(zip(states, inputs))
    assert set(scenes[:-1]) == {(r, p) for r in range(10) for p in range(10)}
    parent = {v: v for v in scenes}

    def root(v):
        while v != parent[v]:
            v = parent[v]
        return v

    nxt = {}
    for v, u in zip(scenes, scenes[1:]):
        previous = nxt.setdefault(v, u)
        assert previous[0] == u[0] == v[1]
        parent[root(u)] = root(previous)
    blocks = defaultdict(set)
    for v in parent:
        blocks[root(v)].add(v[1])
    return [[tuple(sorted(g)) for (r, _), g in blocks.items() if r == i] for i in range(10)]


def count_names(rows):
    # Fix the names at digit zero. At each other digit every name is used once.
    free = []
    occupied = [0] * 10
    for r, row in enumerate(rows):
        assert sorted(p for g in row for p in g) == list(range(10))
        for g in row:
            mask = sum(1 << p for p in g)
            if 0 in g:
                occupied[r] = mask
            else:
                free.append(mask)

    def search(todo):
        if not todo:
            return int(all(v == 1023 for v in occupied))
        best = 11
        for j, mask in enumerate(todo):
            names = [i for i, v in enumerate(occupied) if not (v & mask)]
            if not names:
                return 0
            if len(names) < best:
                k, possible, best = j, names, len(names)
        total = 0
        for i in possible:
            occupied[i] |= todo[k]
            total += search(todo[:k] + todo[k+1:])
            occupied[i] ^= todo[k]
        return total

    return search(free)


def check():
    if not __debug__:
        raise RuntimeError("Run without -O")
    lower = 2*10*10 + 2 - 10 - 2**3 - (10-1-3)*5
    assert len(QUESTION) == lower == 154
    answer = QUESTION[1:] + "0"
    assert int(answer) == (10*int(QUESTION)) % (10**154)
    rows = groups(QUESTION)
    assert sorted(map(len, rows)) == [4]*3 + [5]*7
    assert count_names(rows) == 1
    print("input ", QUESTION)
    print("output", answer)
    for r, row in enumerate(rows):
        print(r, *("".join(map(str, g)) for g in row))
    print("PASS: 100 scenes before the last digit, 47 blocks, 1 normalized naming, 154 digits")


if __name__ == "__main__":
    check()
