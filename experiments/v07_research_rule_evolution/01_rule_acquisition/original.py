"""Choose the next question with different stocks of patterns in hand."""
import csv
import json
import random
import sys
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

BUDGET = 6
INPUTS = range(256)
STRATEGIES = ("random", "directed", "ends", "stock2", "scrambled", "stock3")
# A set of inputs is a 256-bit integer. DOWN[x] and UP[x]: inputs at or below x, at or above x.
DOWN = [sum(1 << y for y in INPUTS if y & x == y) for x in INPUTS]
UP = [sum(1 << y for y in INPUTS if y & x == x) for x in INPUTS]


def cells(features):
    """Split the inputs by the values of the chosen features."""
    parts = [0] * (1 << len(features))
    for x in INPUTS:
        parts[sum((x >> f & 1) << i for i, f in enumerate(features))] |= 1 << x
    return parts


def ones_of(table, parts):
    """The set of inputs where a rule, given as a truth table, answers 1."""
    return sum(part for i, part in enumerate(parts) if table >> i & 1)


def kind(table, width):
    """Where the limit of AND and OR shows.

    monotone: nowhere, no counterexample exists. edge: at the all-0 or the all-1 input,
    where a formula of AND and OR must answer 0 and 1. middle: only in between.
    """
    last = (1 << width) - 1
    if all((table >> a & 1) <= (table >> b & 1)
           for b in range(last + 1) for a in range(b + 1) if a & b == a):
        return "monotone"
    return "middle" if (table & 1, table >> last & 1) == (0, 1) else "edge"


def stock(width):
    """Every distinct rule on at most `width` features. votes[x]: the patterns that answer 1 at x."""
    rules = sorted({ones_of(table, parts)
                    for parts in map(cells, combinations(range(8), width))
                    for table in range(1 << (1 << width))})
    votes = [int("".join("01"[rule >> x & 1] for rule in rules), 2) for x in INPUTS]
    return len(rules), votes


def scramble(patterns, seed):
    """As many patterns, but each input borrows the answers of another one."""
    size, votes = patterns
    return size, random.Random(f"scramble {seed}").sample(votes, 256)


def choose(strategy, pool, step, ones, zeros, left, votes):
    if strategy == "random":
        return pool[0]
    if strategy == "directed":  # v0.2: most comparisons with the inputs already seen
        return max(pool, key=lambda x: (ones & DOWN[x]).bit_count() + (zeros & UP[x]).bit_count())
    if strategy == "ends":  # most ones, then most zeros, whatever the answers were
        return (min if step % 2 else max)(pool, key=int.bit_count)
    total = left.bit_count()

    def promise(x):
        # Patterns that expect the proving answer here. Ties go to the input that splits them best.
        yes = (left & votes[x]).bit_count()
        proving = (total - yes if ones & DOWN[x] else 0) + (yes if zeros & UP[x] else 0)
        return proving, min(yes, total - yes)

    return max(pool, key=promise)  # the first of the random order once no pattern is left


def audit(truth, first, pool, strategy, patterns=(0, None)):
    """See the first inputs, then ask. Only answers to these inputs are read from `truth`."""
    size, votes = patterns
    ones, zeros, left = 0, 0, (1 << size) - 1
    pool, asked = list(pool), []
    for turn in range(len(first) + BUDGET):
        if turn < len(first):
            x = first[turn]
        else:
            x = choose(strategy, pool, len(asked), ones, zeros, left, votes)
            pool.remove(x)
            asked.append(x)
        bit = truth >> x & 1
        other = zeros & UP[x] if bit else ones & DOWN[x]
        if other:
            y = other.bit_length() - 1
            return asked, [x, y] if bit else [y, x]
        if bit:
            ones |= 1 << x
        else:
            zeros |= 1 << x
        if size:
            left &= votes[x] if bit else ~votes[x]
    return asked, None


def three_inputs():
    """All 256 rules on three features, on the 200 draws of v0.1 and v0.2."""
    for seed in range(200):
        rng = random.Random(seed)
        parts = cells(rng.sample(range(8), 3))
        ids = rng.sample(range(256), 256)
        for table in range(256):
            yield 3, seed, table, kind(table, 3), ones_of(table, parts), ids


def four_inputs():
    """2,000 rules that need a fourth feature, so that no stock holds them."""
    for seed in range(2000):
        rng = random.Random(seed)
        parts = cells(rng.sample(range(8), 4))
        ids = rng.sample(range(256), 256)
        while True:
            table = rng.getrandbits(16)
            needed = all(any((table >> c ^ table >> (c ^ 1 << i)) & 1 for c in range(16))
                         for i in range(4))
            if needed and kind(table, 4) == "middle":
                break
        yield 4, seed, table, "four_inputs", ones_of(table, parts), ids


def run(stocks):
    drawn = None
    for source in (three_inputs, four_inputs):
        for width, seed, table, group, truth, ids in source():
            if drawn != (width, seed):
                drawn = width, seed
                stocks["scrambled"] = scramble(stocks["stock3"], seed)
            yield width, seed, table, group, {
                s: audit(truth, ids[:8], ids[32:128], s, stocks.get(s, (0, None)))
                for s in STRATEGIES}


def main(trace):
    stocks = {"stock2": stock(2), "stock3": stock(3)}
    rules, groups = defaultdict(Counter), defaultdict(Counter)
    for width, seed, table, group, record in run(stocks):
        if trace:
            print(json.dumps([width, seed, table, record]))
        for tally in (groups[group], rules[table, group]) if width == 3 else (groups[group],):
            tally["runs"] += 1
            tally["initial"] += not record["random"][0]  # proved before any question
            for s, (asked, proof) in record.items():
                tally[s] += proof is not None
                tally[s + "_questions"] += len(asked)

    columns = ["runs", "initial"] + [c for s in STRATEGIES for c in (s, s + "_questions")]
    with open("results.csv", "w", encoding="utf-8", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["rule", "group"] + columns)
        # rule: the outputs for abc = 000, 100, 010, 110, 001, 101, 011, 111.
        out.writerows([f"{table:08b}"[::-1], group] + [tally[c] for c in columns]
                      for (table, group), tally in rules.items())
    summary = {"patterns": {name: size for name, (size, _) in stocks.items()}, **groups}
    Path("summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main("--trace" in sys.argv)
