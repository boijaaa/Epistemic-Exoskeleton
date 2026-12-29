"""Check the results another way, then run run.py again and compare every file.

Nothing here comes from v0.3 or run.py. An observation "contradicts" another when
switching some inputs on turned the answer off. AND and OR can never do that. The
question "does a contradiction survive whichever r observations are left out?" is
answered without trying them all: the fewest observations that touch every
contradiction equals the largest number of contradictions that share no observation
(Konig's theorem), so the rule should accept exactly when that number is above r.
"""
import csv
import random
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(name):
    with (RESULTS / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def observe(seed, target):
    rng = random.Random(seed)
    a, b, _ = rng.sample(range(8), 3)
    ids = rng.sample(range(256), 256)[:32]
    on = [{i for i in range(8) if x >> i & 1} for x in ids]
    return on, [int((a in s) != (b in s) if target == "xor" else a in s and b in s) for s in on]


def fewest(on, answers):
    """Fewest answers that must be wrong if AND and OR are in fact enough."""
    below = {i: [j for j in range(32) if not answers[j] and on[i] <= on[j]]
             for i in range(32) if answers[i]}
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


def told(target, seed, positions):
    on, answers = observe(seed, target)
    for i in map(int, positions.split()):
        answers[i] ^= 1
    return on, answers


def main():
    trials = read("trials.csv")
    keys = Counter((r["target"], r["lies"], r["seed"], r["draw"]) for r in trials)
    require(len(trials) == 8400 and max(keys.values()) == 1, "missing or repeated trials")
    totals = {}
    for r in trials:
        m = int(r["lies"])
        require(len(set(r["positions"].split())) == m, "wrong number of lies")
        need = fewest(*told(r["target"], int(r["seed"]), r["positions"]))
        require(bool(r["table"]) == (need > 0) and r["table"] in ("", "10"), f"table differs {r}")
        for k in (1, 2, 3):
            require(int(r[f"keep_{k}"]) == (need > k), f"decision differs {r}")
        # AND can always be rescued by blaming the lies themselves.
        require(r["target"] == "xor" or need <= m, f"more needed than told {r}")
        t = totals.setdefault((r["target"], r["lies"]), Counter())
        t.update(trials=1, made=need > 0, keep_1=need > 1, keep_2=need > 2, keep_3=need > 3)
    for r in read("summary.csv"):
        t = totals.pop((r["target"], r["lies"]))
        require(all(int(r[k]) == t[k] for k in ("trials", "made", "keep_1", "keep_2", "keep_3")),
                f"summary differs {r}")
    require(not totals, "summary is incomplete")
    print(f"{len(trials)} trials: every decision agrees with the second method")

    chosen = read("chosen.csv")
    require(len(chosen) == 400, "missing chosen lies")
    for c in chosen:
        if c["positions"]:
            require(len(set(c["positions"].split())) == int(c["lies"]) and
                    fewest(*told("and", int(c["seed"]), c["positions"])) > int(c["left_out"]),
                    f"chosen lies do not work {c}")
    print(f"chosen lies: {sum(bool(c['positions']) for c in chosen)} of 400 get past the rule")

    # The single lies drawn in v0.3 must give the numbers published there.
    made = kept = 0
    for seed in range(200):
        need = fewest(*told("and", seed, str(random.Random(87000 + seed).randrange(32))))
        made, kept = made + (need > 0), kept + (need > 1)
    require((made, kept) == (127, 0), "v0.3 numbers not recovered")
    print("v0.3: 127 of 200 fooled by one lie, 0 of 200 after leaving one out")

    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([sys.executable, str(HERE / "run.py"), "--out", tmp], check=True,
                       stdout=subprocess.DEVNULL)
        for name in ("trials.csv", "summary.csv", "chosen.csv"):
            require((Path(tmp) / name).read_bytes() == (RESULTS / name).read_bytes(),
                    f"{name} changed")
    print("run.py: all 3 files reproduced")


if __name__ == "__main__":
    main()
