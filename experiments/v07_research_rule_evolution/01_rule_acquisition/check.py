"""Read-only replay of both primary traces. Run with python check.py (stdlib)."""
import csv
import gzip
import hashlib
import random
import re
from collections import Counter
from functools import lru_cache
from pathlib import Path

import original

ROOT = Path(__file__).resolve().parent
SEEDS = {"test": range(30000, 30128), "transfer": range(40000, 48192)}
TOKEN = re.compile(r"([LH])([0-9]{3})\.([01])")
PLAN_HASH = "bf816684d2009f920effa97a4a5df8033ba6f64d972ed578c8c1e4abdc6ebc2a"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_plan():
    manifest = {}
    for line in (ROOT / "plan.sha256").read_text(encoding="utf-8").splitlines():
        digest, name = line.split()
        manifest[name] = digest
    require(manifest.get("PLAN.md") == PLAN_HASH, "unexpected plan fingerprint")
    for name in ("PLAN.md", "original.py", "alpha.py", "beta.py"):
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        require(actual == manifest[name], f"changed file {name}")


def classify(table, width):
    # Testing only covering edges suffices by transitivity.
    domain = range(1 << width)
    outputs = [(table >> x) & 1 for x in domain]
    if all(outputs[x] <= outputs[x | (1 << i)] for x in domain for i in range(width)):
        return "monotone"
    return "middle" if outputs[0] == 0 and outputs[-1] == 1 else "edge"


def uses_four(table):
    for step in (1, 2, 4, 8):
        if not any(((table >> x) ^ (table >> (x + step))) & 1
                   for x in range(16) if not x & step):
            return False
    return True


@lru_cache(maxsize=160)
def layout(seed, width):
    rng = random.Random(seed)
    features = rng.sample(range(8), width)
    ids = rng.sample(range(256), 256)
    projection = tuple(sum(1 << j for j, f in enumerate(features) if x & (1 << f))
                       for x in range(256))
    draw = None
    if width == 4:
        while True:
            draw = rng.getrandbits(16)
            if uses_four(draw) and classify(draw, 4) == "middle":
                break
    return projection, ids[:8], ids[32:128], draw


def parse(trace):
    result = []
    for token in trace.split("|") if trace else ():
        match = TOKEN.fullmatch(token)
        require(match, f"invalid query {token!r}")
        direction, x, bit = match.groups()
        result.append((direction, int(x), int(bit)))
    require(len(result) <= 6, "over budget")
    return result


def witness(observations):
    # Use direct comparisons, independent of the proposal masks and stock.
    for x, bit in observations:
        if bit:
            for y, other in observations:
                if not other and x & y == x:
                    return x, y
    return None


# For each observed input, which possible new inputs could complete a proof?
LOW = [sum(1 << x for x in range(256) if x & y == x) for y in range(256)]
HIGH = [sum(1 << x for x in range(256) if x & y == y) for y in range(256)]


def proposals(pool, left, votes, low, high):
    # Maximize each direction separately, breaking ties in original pool order.
    n = left.bit_count()
    best_l = best_h = (-1, -1, -256)
    for i, x in enumerate(pool):
        yes = (left & votes[x]).bit_count()
        no = n - yes
        split = min(yes, no)
        best_l = max(best_l, (yes if low >> x & 1 else 0, split, -i))
        best_h = max(best_h, (no if high >> x & 1 else 0, split, -i))
    return ("L" if best_l >= best_h else "H",
            {"L": pool[-best_l[2]], "H": pool[-best_h[2]]})


def replay(name, trace, first, candidates, label, stock, cache):
    observed = first.copy()
    proof = witness(observed)
    if proof:
        require(not trace, "queries after initial proof")
        return proof
    size, votes = stock
    left = (1 << size) - 1
    low = high = 0
    for x, bit in observed:
        left &= votes[x] if bit else ~votes[x]
        if bit:
            high |= HIGH[x]
        else:
            low |= LOW[x]
    pool = candidates.copy()
    directions = ""
    history = ()
    for direction, x, bit in trace:
        require(not proof, "continued after proof")
        require(x in pool, f"duplicate or unavailable input {x}")
        # Only previously observed labels enter the scores. Reuse identical prefixes.
        if history not in cache:
            cache[history] = proposals(pool, left, votes, low, high)
        expected, options = cache[history]
        if name == "cap3":
            if directions.endswith("LLL"):
                expected = "H"
            elif directions.endswith("HHH"):
                expected = "L"
        require((direction, x) == (expected, options[expected]),
                f"{name} expected {expected}{options[expected]}, got {direction}{x}")
        require(bit == label(x), f"incorrect answer at {x}")
        pool.remove(x)
        observed.append((x, bit))
        proof = witness(observed)
        directions += direction
        history += (x,)
        left &= votes[x] if bit else ~votes[x]
        if bit:
            high |= HIGH[x]
        else:
            low |= LOW[x]
    require(proof or len(trace) == 6, "stopped without proof before budget")
    return proof


def check_row(row, stock, seen, counts):
    split, seed, table = row["split"], int(row["seed"]), int(row["table"])
    require(split in SEEDS and seed in SEEDS[split], "unexpected split or seed")
    width = 3 if split == "test" else 4
    project, first, candidates, draw = layout(seed, width)
    require((0 <= table < 256) if width == 3 else table == draw, "wrong truth table")
    key = split, seed, table
    require(key not in seen, "duplicate case")
    seen.add(key)
    group = classify(table, width)
    expected_group = group if width == 3 else "four"
    require(row["group"] == expected_group, f"wrong group {row['group']!r}")

    def label(x):
        return (table >> project[x]) & 1

    initial = [(x, label(x)) for x in first]
    require(row["initial"] == str(int(bool(witness(initial)))), "initial proof mismatch")
    free, cap = parse(row["free"]), parse(row["cap3"])
    require(free[:1] == cap[:1], "first queries differ")
    cache = {}
    free_proof = replay("free", free, initial, candidates, label, stock, cache)
    cap_proof = replay("cap3", cap, initial, candidates, label, stock, cache)
    if "hits" in row:
        hits = "".join(str(int(bool(pair))) for pair in (free_proof, cap_proof))
        require(row["hits"][:2] == hits, "free/cap3 hit flags differ from observed proofs")
    if group == "monotone":
        require(not (free_proof or cap_proof), "proof on a monotone case")
    if seed < SEEDS[split].start + (4 if width == 3 else 256):
        truth = sum(label(x) << x for x in range(256))
        queries, pair = original.audit(truth, first, candidates, "stock3", stock)
        require(queries == [x for _, x, _ in free], "original.audit questions differ")
        require(bool(pair) == bool(free_proof), "original.audit proof status differs")
        if pair:
            a, b = pair
            viewed = set(first + queries)
            require(a in viewed and b in viewed and a & b == a and label(a) > label(b),
                    "invalid original.audit witness")
        counts["audit"] += 1
    counts[split] += 1
    counts["monotone"] += group == "monotone"


def main():
    verify_plan()
    stock = original.stock(3)
    seen, counts = set(), Counter()
    with gzip.open(ROOT / "results" / "traces.csv.gz", "rt", encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        for row in reader:
            try:
                check_row(row, stock, seen, counts)
            except (ValueError, KeyError, TypeError) as exc:
                raise ValueError(f"line {reader.line_num}, seed {row.get('seed')}, "
                                 f"table {row.get('table')}: {exc}") from exc
    # Unique, in-range keys at full cardinality imply complete seed/table coverage.
    require(counts["test"] == 128 * 256 and counts["monotone"] == 128 * 20,
            "incomplete three-variable cases")
    require(counts["transfer"] == 8192, "incomplete four-variable cases")
    require(counts["audit"] == 1280, "incomplete reference checks")
    print(f"Verified plan hashes, free/cap3 replay for {counts['test']} test + "
          f"{counts['transfer']} transfer cases, {counts['audit']} original.audit comparisons.")


if __name__ == "__main__":
    main()
