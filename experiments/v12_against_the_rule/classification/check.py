"""Check the rule classification, using only Python's standard library.
Use --repo to also compare the supplied certificates with the repository's
Lean declarations. This text comparison does not check Lean proofs.
"""
import argparse
import csv
import json
from pathlib import Path
import re
from collections import Counter

import walk
import wall73

HERE = Path(__file__).resolve().parent
NO_WALK = {30, 45, 75, 86, 89, 101, 135, 149}
COPIES = {110, 124, 137, 193}


def catalogue(path):
    text = path.read_text(encoding="utf-8").split("def catalogue :")[1]
    text = text.split("theorem catalogue_size")[0]
    entries = re.findall(r'^  \((\d+), (\d+), (\d+), shape "([01]*)" \[(.*)\]\)', text, re.M)
    return [[int(r), int(p), int(t), prefix,
             [list(pair) for pair in re.findall(r'\("([01]*)", "([01]*)"\)', tail)]]
            for r, p, t, prefix, tail in entries]


def compare_repo(root, shapes):
    v9 = root / "v09_walk_this_way" / "oeis_empirical_15.lean"
    v11 = root / "v11_you_know_my_name"
    assert catalogue(v9) == shapes
    s = (v11 / "remaining_28.lean").read_text(encoding="utf-8")
    tables = {}
    for label, r, p, c, spec in re.findall(
            r'def z(\d+) : Zoom := ⟨(\d+), (\d+), (-?\d+), \[(.*?)\]⟩', s, re.S):
        assert label == r
        entries = re.findall(r'⟨\[([\d, ]+)\], (true|false), (true|false)⟩', spec)
        tables[int(r)] = [int(p), int(c), [
            [list(map(int, nums.split(','))), int(a == 'true'), int(b == 'true')]
            for nums, a, b in entries]]
    assert tables == walk.tables
    s8 = (v11 / "no_walk_8.lean").read_text(encoding="utf-8")
    rules = re.search(r'theorem no_walk \(R : Nat\) \(hR : R ∈ \[([0-9, ]+)\]', s8)
    assert rules and set(map(int, rules[1].split(','))) == NO_WALK
    print("Lean data matched (source comparison only)")


def out(rule, state, word):
    """A radius-one update as a left-to-right scan with two bits of memory."""
    bits = []
    for digit in word:
        code = 2 * state + int(digit)
        bits.append(str((rule >> code) & 1))
        state = code % 4
    return ''.join(bits), state


def verify_shape(rule, period, start, prefix, blocks):
    assert period > 0 and start >= 0 and blocks
    assert sum(len(v) for v, _ in blocks) == 2 * period
    row, bg = '1', 0
    for _ in range(start):
        row, _ = out(rule, 3 * bg, row + str(bg) * 2)
        bg = (rule >> (7 * bg)) & 1
    assert row == prefix + ''.join(u for _, u in blocks)
    first_bg = bg
    # Increase s by one. Each extra v is put in the preceding fixed word.
    target = [(v, u + (blocks[i+1][0] if i+1 < len(blocks) else ''))
              for i, (v, u) in enumerate(blocks)]
    head = prefix + blocks[0][0]
    for _ in range(period):
        prefix, state = out(rule, 3 * bg, prefix)
        image = []
        for i, (v, u) in enumerate(blocks):
            ov, returned = out(rule, state, v)
            assert v and returned == state
            if i == len(blocks) - 1:
                u += str(bg) * 2
            ou, state = out(rule, state, u)
            image.append((ov, ou))
        blocks = image
        bg = (rule >> (7 * bg)) & 1
    assert bg == first_bg
    # (cV)^s c = c (Vc)^s lets us move a common first digit to the left.
    for (v, u), (expected_v, expected_u) in zip(blocks, target):
        while len(prefix) < len(head):
            assert u and v[0] == u[0]
            prefix, v, u = prefix + v[0], v[1:] + v[0], u[1:]
        assert prefix == head and v == expected_v
        prefix, head = u, expected_u
    assert prefix == head


def closure(start, successors):
    seen = {start}
    queue = [start]
    for x in queue:
        for nxt in successors(x):
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return queue


def verify_table(rule):
    """Check both the initial condition and local law on all digit prefixes."""
    p, c, table = walk.tables[rule]
    for row, neg, pos in table:
        # Sign extension is immaterial once all time digits have been consumed.
        assert table[row[0]][2] == pos and table[row[1]][1] == neg

    def first(x):
        state, zero = x
        for bit in (0, 1):
            yield table[state][0][bit], zero and not bit

    for state, zero in closure((0, True), first):
        assert table[state][1:] == [0, int(zero)]

    def move(item, i, j):
        state, u, v = item
        a, h = divmod(i + u, p)
        b, k = divmod(j + v, 2)
        return table[state][0][2*h + k], a, b

    def finish(item, sign):
        state, t, y = item
        y += sign
        while t or y not in (-1, 0):
            t, i = divmod(t, p)
            y, j = divmod(y, 2)
            state = table[state][0][2*i + j]
        return table[state][y+2]

    # Read (t+1, y+1-c), (t,y), (t,y+1), (t,y+2) simultaneously.
    def children(quad):
        for i in range(p):
            for j in range(2):
                yield tuple(move(item, i, j) for item in quad)

    initial = ((0, 1, 1-c), (0, 0, 0), (0, 0, 1), (0, 0, 2))
    for quad in closure(initial, children):
        for sign in (-1, 0):
            new, a, b, d = [finish(item, sign) for item in quad]
            assert new == (rule >> (4*a + 2*b + d)) & 1


def check(repo=False):
    shapes = json.loads((HERE / "shapes.json").read_text(encoding="utf-8"))
    if repo:
        compare_repo(HERE.parents[1], shapes)
    result = {}

    def put(r, status, basis, period=''):
        assert r not in result
        result[r] = [str(r), status, basis, str(period)]

    assert len(shapes) == 219
    for r, p, t, prefix, blocks in shapes:
        verify_shape(r, p, t, prefix, blocks)
        put(r, 'yes', 'v09', p)
    for r in NO_WALK:
        put(r, 'no', 'v11_no_walk')
    print("219 shape certificates checked. Using the v0.11 theorem for 8 negative rules.")
    assert len(walk.tables) == 24
    for r in walk.tables:
        verify_table(r)
        walk.proof(r)
        ts = [(4**k - 1)//3 for k in range(2, 7)]
        rows = walk.actual(r, ts)
        for k, t in enumerate(ts, 2):
            pop = rows[t].bit_count()
            assert (2*t+1-pop if walk.bg(r, t) else pop) == walk.formula(r, k)
        put(r, 'no', 'v11_table_plus_population')
    print("24 transition tables and exact recurrence certificates checked")
    for r, mirror in ((110, 124), (137, 193)):
        for i in range(8):
            j = 4*(i % 2) + (i & 2) + (i >> 2)
            assert (r >> i) & 1 == (mirror >> j) & 1
        walk.walk110(r)
    for r in COPIES:
        put(r, 'yes', 'v11_settled_plus_block_construction', walk.P)
    wall73.check()
    put(73, 'open', 'multiple_of_7_at_least_231')
    with (HERE / 'classification.csv').open(encoding='utf-8', newline='') as f:
        data = list(csv.reader(f))
    assert data[0] == ['rule', 'walk', 'basis', 'period_witness']
    assert set(result) == set(range(256))
    assert data[1:] == [result[i] for i in range(256)]
    assert Counter(r[1] for r in data[1:]) == {'yes': 223, 'no': 32, 'open': 1}
    print("PASS: yes 223, no 32, open 1 (Rule 73)")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', action='store_true')
    check(parser.parse_args().repo)
