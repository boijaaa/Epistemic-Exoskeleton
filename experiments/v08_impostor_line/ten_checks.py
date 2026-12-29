"""Recount, from the saved records of v0.7, how many of its ten checks stop each defect.

Reads the v0.7 result files only. The rows with one defect say who else would have
noticed it. The shared_source rows swap the two compared columns for the report and for
the recalculation alike. Everything here is a synthetic report made for that study.
"""
import csv
from collections import Counter, defaultdict
from pathlib import Path

RESULTS = (Path(__file__).resolve().parent.parent /
           "v07_research_rule_evolution" / "02_rule_ablation" / "results")
NAMES = "I II III IV V VI VII VIII IX X".split()


def read(name):
    with (RESULTS / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def checks(mask):
    return " ".join(n for i, n in enumerate(NAMES) if int(mask) >> i & 1)


def main():
    stopped = defaultdict(Counter)
    for r in read("single_fault.csv"):
        stopped[r["rule"]][checks(r["alerts"])] += 1
    for name in NAMES:
        print(f"defect {name}: stopped by {dict(stopped[name])}")
        require(stopped[name] == {"V X" if name == "V" else name: 64}, f"defect {name} changed")

    let_through = {r["remove"]: int(r["defective"]) for r in read("ablation.csv")}
    print("defective reports let through without each check:", let_through)
    require([n for n in NAMES if let_through[n] == 0] == ["V"], "ablation changed")

    shared = read("shared_source.csv")
    wrong = [r for r in shared if int(r["wrong"])]
    require(all(int(r["shown"]) == -int(r["delta"]) for r in shared), "columns are not swapped")
    silent = sum(int(r["same_source"]) == 0 for r in wrong)
    reread = Counter(checks(r["locked_source"]) for r in wrong)
    print(f"columns swapped on both sides: {len(shared)} reports, {len(wrong)} with the sign"
          f" reversed, {silent} of them pass all ten checks")
    print("the same reports after rereading the source:", dict(reread))
    require((len(shared), len(wrong), silent, reread) == (64, 54, 54, {"X": 54}),
            "shared source changed")


if __name__ == "__main__":
    main()
