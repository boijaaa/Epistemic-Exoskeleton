"""Two lies that contradict each other, and the ways of doubting that they get past.

Every pair among the 32 answers to a AND b is flipped, for each of the 200 sets. A
"contradiction" is an answer 1 whose inputs are all on in an answer 0. AND and OR never
allow one, so any contradiction left standing makes the reader believe in a new operator.
"""
import argparse
import csv
import sys
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check  # noqa: E402

PAIRS = list(combinations(range(32), 2))
FIELDS = ("pairs", "one_out", "two_out", "partners_only", "exposed", "after_exposure",
          "accuser_cleared")


def contradictions(on, answers):
    """Each contradiction as the two bits of the answers in it."""
    return [1 << i | 1 << j for i in range(32) if answers[i]
            for j in range(32) if not answers[j] and on[i] <= on[j]]


def stands(found, doubted):
    """Does some contradiction remain whichever of these sets of answers is left out?"""
    return bool(found) and all(any(not c & d for c in found) for d in doubted)


def judge(found, liars):
    """What each way of doubting still believes. Every belief here is mistaken."""
    single = [1 << i for i in range(32)]
    result = dict.fromkeys(FIELDS, 0) | {"pairs": 1}
    if not stands(found, single):
        return result
    result["one_out"] = 1
    everyone = [1 << i | 1 << j for i, j in PAIRS]
    result["two_out"] = int(stands(found, everyone))
    # Two answers that contradict each other are taken not to be partners.
    quarrel = set(found)
    result["partners_only"] = int(stands(found, [d for d in everyone if d not in quarrel]))
    # One liar is exposed and left out. The other is still in play.
    for liar in liars:
        gone = 1 << liar
        rest = [c for c in found if not c & gone]
        cleared = {c ^ gone for c in found if c & gone}
        result["exposed"] += 1
        result["after_exposure"] += stands(rest, single)
        result["accuser_cleared"] += stands(rest, [d for d in single if d not in cleared])
    return result


def verify(on, answers, liars, result):
    """The same decisions from the fewest wrong answers, without leaving answers out."""
    need = check.fewest(on, answers)
    assert (need > 1, need > 2) == (bool(result["one_out"]), bool(result["two_out"]))
    if not result["one_out"]:
        return
    pairs = [(i, j) for i in range(32) if answers[i]
             for j in range(32) if not answers[j] and on[i] <= on[j]]
    # Pairs that explain everything: one end of the first contradiction must be in them.
    explain = {frozenset((u, v)) for u in pairs[0] for v in range(32)
               if v != u and all(u in p or v in p for p in pairs)}
    quarrels = {frozenset(p) for p in pairs}
    assert result["partners_only"] == int(explain <= quarrels)
    count = 0
    for liar, other in (liars, liars[::-1]):
        rest = [p for p in pairs if liar not in p]
        blame = {v for v in range(32) if all(v in p for p in rest)}
        assert not rest or other in blame
        count += bool(rest) and all(frozenset((liar, v)) in quarrels for v in blame - {liar})
    assert (result["after_exposure"], result["accuser_cleared"]) == (0, count)


def main(out):
    totals = {kind: dict.fromkeys(FIELDS, 0) for kind in ("quarrel", "no_quarrel")}
    for seed in range(200):
        on, truth = check.observe(seed, "and")
        for liars in PAIRS:
            answers = [1 - y if i in liars else y for i, y in enumerate(truth)]
            found = contradictions(on, answers)
            result = judge(found, liars)
            verify(on, answers, liars, result)
            kind = "quarrel" if 1 << liars[0] | 1 << liars[1] in found else "no_quarrel"
            for key in FIELDS:
                totals[kind][key] += result[key]
    out.mkdir(parents=True, exist_ok=True)
    with (out / "line_cut.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(("lies",) + FIELDS)
        for kind, t in totals.items():
            writer.writerow([kind] + [t[k] for k in FIELDS])
            print(kind, t)
    print("all 99200 pairs judged the same way by the second method")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default=HERE / "results", type=Path)
    main(parser.parse_args().out)
