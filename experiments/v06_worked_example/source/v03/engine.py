"""Unlabelled input columns, observation failures and blank lookup tables.

This module has no task names, target formulas, named new operator, endpoint
detectors, monotone-order test or list of candidate gate tables.
"""
from functools import lru_cache
from itertools import product

N = 8
DOMAIN = 1 << N
LIMIT = 4  # Gates in the downstream formula search, not in failure detection.


def inputs(row):
    return tuple((row >> j) & 1 for j in range(N))


@lru_cache(None)
def closure(columns, table=""):
    """Close short columns under pointwise gate composition to a fixed point."""
    k = len(columns[0])
    pool = set(columns)
    if len(table) == 1:
        pool.add((int(table),) * k)
    while True:
        before = sorted(pool)
        for i, a in enumerate(before):
            if len(table) == 2:
                pool.add(tuple(int(table[t]) for t in a))
            for b in before[:i]:
                pool.add(tuple(x & y for x, y in zip(a, b)))
                pool.add(tuple(x | y for x, y in zip(a, b)))
        if len(pool) == len(before):
            return tuple(before)


def failures(ids, bits, cases=None):
    """Smallest observed obstructions of size 1 or 2, streamed by time.

    For each signature keep the first occurrence. The generator sees only
    attainable output vectors and the missing vector, not IDs or raw examples.
    """
    seen = {}
    for j, row in enumerate(ids):
        for ix in [(j,)] + [(i, j) for i in range(j)]:
            cols = tuple(sorted(set(zip(*(inputs(ids[i]) for i in ix)))))
            wanted = tuple(bits[i] for i in ix)
            reachable = closure(cols)
            if wanted not in reachable:
                sig = (reachable, wanted)
                seen.setdefault(sig, (j + 1, tuple(ids[i] for i in ix)))
                if cases is not None:
                    cases.append((sig, ix))
        yield seen.copy()


def bind(signals, wanted, arity):
    """Infer output slots from the mismatch. Never guess unobserved slots."""
    slots = [None] * (1 << arity)
    for k, value in enumerate(wanted):
        address = 0
        for signal in signals:
            address = 2 * address + signal[k]
        if slots[address] is not None and slots[address] != value:
            return None
        slots[address] = value
    if None in slots:
        return None
    return "".join(map(str, slots))


@lru_cache(None)
def induce(log, min_arity=0):
    """Try increasing slot counts. A proposal must clear every logged failure."""
    if not log:
        return "no_failure", ""
    longest = max(len(goal) for _, goal in log)
    # More slots than examples in any witness cannot all be bound by one.
    for arity in range(min_arity, longest.bit_length()):
        attempts = set()
        for cols, goal in log:
            for signals in product(cols, repeat=arity):
                table = bind(signals, goal, arity)
                if table is None or table in attempts:
                    continue
                attempts.add(table)
                if all(y in closure(xs, table) for xs, y in log):
                    return "induced", table
    return "unresolved", ""


def hypotheses(table):
    """All distinct functions of eight inputs with at most LIMIT tree gates.

    Compute without any task labels. Keep the earliest representative, in
    increasing gate count and deterministic generation order.
    """
    atoms = {sum(((x >> j) & 1) << x for x in range(DOMAIN)): f"x{j}"
             for j in range(N)}
    layers = [atoms]
    found = dict(atoms)
    for k in range(1, LIMIT + 1):
        additional = {}

        def put(value, expr):
            if value not in found:
                additional.setdefault(value, expr)

        if k == 1 and len(table) == 1:
            put(sum(int(table) << x for x in range(DOMAIN)), "g()")
        if len(table) == 2:
            for col, name in layers[k - 1].items():
                value = sum(int(table[(col >> x) & 1]) << x for x in range(DOMAIN))
                put(value, f"g({name})")
        for i in range((k+1)//2):
            j = k-1-i
            for a, p in layers[i].items():
                for b, q in layers[j].items():
                    put(a & b, f"({p}&{q})")
                    put(a | b, f"({p}|{q})")
        layers.append(additional)
        found.update(additional)
    return [(v, s, k) for k, layer in enumerate(layers) for v, s in layer.items()]


class Index:
    def __init__(self, table):
        self.items = hypotheses(table)
        self.all = (1 << len(self.items)) - 1
        # Transpose the truth table into one bit mask per input.
        buf = [bytearray((len(self.items) + 7) // 8) for _ in range(DOMAIN)]
        for i, (col, _, _) in enumerate(self.items):
            place, bit = divmod(i, 8)
            marker = 1 << bit
            while col:
                x = col.bit_length() - 1
                buf[x][place] |= marker
                col -= 1 << x
        self.mask = [int.from_bytes(b, 'little') for b in buf]

    def consistent(self, ids, labels):
        possible = self.all
        for x, y in zip(ids, labels, strict=True):
            hit = possible & self.mask[x]
            possible = hit if y else possible - hit
            if not possible:
                break
        return possible

    def fit(self, ids, labels):
        possible = self.consistent(ids, labels)
        return self.items[(possible & -possible).bit_length() - 1] if possible else None


@lru_cache(None)
def search(table):
    return Index(table)
