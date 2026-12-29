"""Flip some of the 32 observed answers and ask the v0.3 generator what it believes.

The rule under test comes from v0.3: accept a new operator only when the same table
is still needed after any one observation is left out. Here any r may be left out.
Uses the unchanged data.py and engine.py of v0.3 and the Python 3.12 standard library.
"""
import argparse
import csv
import random
import sys
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "v03_operator_synthesis"))
import data  # noqa: E402
import engine  # noqa: E402

SEEDS, DRAWS, SEEN = range(200), 5, 32
LIES = (0, 1, 2, 3, 4)
LEFT_OUT = (1, 2, 3)
# v0.3 calls a AND b "pair". AND needs no new operator, XOR needs negation.
TARGETS = {"and": "pair", "xor": "xor"}


def observe(seed, target):
    variables, order = data.split(seed)
    truth = data.target(variables, TARGETS[target])
    ids = order[:SEEN]
    return ids, [truth[x] for x in ids]


def tell(answers, liars):
    return [1 - y if i in liars else y for i, y in enumerate(answers)]


def propose(ids, answers):
    """The table v0.3 builds, with every failure and the observations behind it."""
    cases = []
    log = list(engine.failures(ids, answers, cases))[-1]
    return cases, engine.induce(tuple(log))[1]


def survives(cases, table, r):
    """Is the same table still built whichever r observations are left out?"""
    if not table:
        return False
    behind = {}
    for failure, ix in cases:
        behind.setdefault(failure, set()).add(sum(1 << i for i in ix))
    judged = {}
    for left in combinations([1 << i for i in range(SEEN)], r):
        gone = sum(left)
        rest = tuple(f for f, masks in behind.items() if any(not m & gone for m in masks))
        if rest not in judged:
            judged[rest] = engine.induce(rest)[1] == table
        if not judged[rest]:
            return False
    return True


def random_lies(target, m, seed, draw):
    # The names of the draws are part of the record: they fix which answers are flipped.
    name = f"lies-{m}-{seed}-{draw}" if target == "and" else f"{target}-{m}-{seed}-{draw}"
    return sorted(random.Random(name).sample(range(SEEN), m))


def chosen_lies(m, r):
    """For each set of 32, look for m lies that get past the rule that leaves out r."""
    for seed in SEEDS:
        ids, answers = observe(seed, "and")
        options = list(combinations(range(SEEN), m))
        random.Random(seed).shuffle(options)
        found = ""
        for tried, liars in enumerate(options, 1):
            cases, table = propose(ids, tell(answers, liars))
            if survives(cases, table, r):
                found = " ".join(map(str, liars))
                break
        yield dict(lies=m, left_out=r, seed=seed, tried=tried, positions=found)


def save(path, rows):
    with path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main(out):
    out.mkdir(parents=True, exist_ok=True)
    trials, summary = [], []
    for target in TARGETS:
        for m in LIES:
            block = []
            for seed in SEEDS:
                ids, answers = observe(seed, target)
                for draw in range(DRAWS if m else 1):
                    liars = random_lies(target, m, seed, draw)
                    cases, table = propose(ids, tell(answers, liars))
                    row = dict(target=target, lies=m, seed=seed, draw=draw,
                               positions=" ".join(map(str, liars)), table=table)
                    kept = True
                    for r in LEFT_OUT:  # Failing with r left out means failing with more.
                        kept = kept and survives(cases, table, r)
                        row[f"keep_{r}"] = int(kept)
                    block.append(row)
            trials += block
            summary.append(dict(target=target, lies=m, trials=len(block),
                                made=sum(bool(r["table"]) for r in block),
                                **{f"keep_{r}": sum(b[f"keep_{r}"] for b in block)
                                   for r in LEFT_OUT}))
            print(summary[-1], flush=True)
    chosen = [row for m, r in ((2, 1), (3, 2)) for row in chosen_lies(m, r)]
    for m, r in ((2, 1), (3, 2)):
        part = [c for c in chosen if (c["lies"], c["left_out"]) == (m, r)]
        print(f"{m} chosen lies, {r} left out: fooled {sum(bool(c['positions']) for c in part)}"
              f" of {len(part)}")
    save(out / "trials.csv", trials)
    save(out / "summary.csv", summary)
    save(out / "chosen.csv", chosen)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default=HERE / "results", type=Path)
    main(parser.parse_args().out)
