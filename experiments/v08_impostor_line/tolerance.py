"""How many lies can be tolerated, and why their number cannot be read off the answers.

need = the fewest answers that must be wrong if AND and OR are in fact enough.
Accept a new operator only when need is above b, the number of lies allowed for.
  - AND with at most b lies: need is at most b, so nothing is accepted by mistake.
  - XOR with at most b lies: one flipped answer moves need by at most 1, so an honest
    need above 2b still leaves more than b, and the operator is still accepted.
Both hold together for every b up to (honest need - 1) // 2.
"""
import argparse
import csv
import random
import sys
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check  # noqa: E402

SIZES = (8, 16, 32, 64, 128, 256)
SEEDS = range(200)


def observe(seed, n):
    rng = random.Random(seed)
    a, b, _ = rng.sample(range(8), 3)
    ids = rng.sample(range(256), 256)[:n]
    both = [x >> a & 1 & x >> b for x in ids]
    either = [(x >> a ^ x >> b) & 1 for x in ids]
    return ids, both, either


def fewest(ids, answers):
    """Largest number of contradicting pairs that share no answer (Konig's theorem)."""
    n = len(ids)
    below = {i: [j for j in range(n) if not answers[j] and ids[i] & ids[j] == ids[i]]
             for i in range(n) if answers[i]}
    partner = {}

    def pair(i, tried):
        for j in below[i]:
            if j not in tried:
                tried.add(j)
                if j not in partner or pair(partner[j], tried):
                    partner[j] = i
                    return True
        return False

    return sum(pair(i, set()) for i in below)


def main(out):
    out.mkdir(parents=True, exist_ok=True)
    rows = []
    for n in SIZES:
        needs = []
        for seed in SEEDS:
            ids, _, answers = observe(seed, n)
            needs.append(fewest(ids, answers))
            if n == 32:  # Same count as check.py, which uses sets of inputs instead.
                assert needs[-1] == check.fewest(*check.observe(seed, "xor"))
        safe = [max((d - 1) // 2, 0) for d in needs]
        rows.append(dict(observations=n, sets=len(needs), need_min=min(needs),
                         need_median=median(needs), need_max=max(needs), safe_min=min(safe),
                         safe_median=median(safe), safe_max=max(safe)))
        print(rows[-1])
    with (out / "tolerance.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)

    moved = 0
    for seed in SEEDS:
        ids, _, answers = observe(seed, 32)
        before = fewest(ids, answers)
        for i in range(32):
            answers[i] ^= 1
            assert abs(fewest(ids, answers) - before) <= 1
            answers[i] ^= 1
            moved += 1
    print(f"{moved} single flips: need never moves by more than 1")

    lies = []
    for seed in SEEDS:
        ids, both, either = observe(seed, 32)
        lies.append(sum(p != q for p, q in zip(both, either)))
        assert fewest(ids, both) == 0
    print(f"XOR told as AND, 32 answers: {min(lies)} to {max(lies)} lies, median "
          f"{median(lies)}, no contradiction in any of {len(lies)} sets")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default=HERE / "results", type=Path)
    main(parser.parse_args().out)
