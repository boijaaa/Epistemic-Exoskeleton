"""One solved four-instruction exercise per learner. Python 3.10+, standard library."""
from collections import Counter, defaultdict
from csv import DictWriter
from functools import lru_cache
from itertools import product, permutations
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
CODE = "PQRS"
WORDS = range(16)
KEYS = tuple(permutations(range(4)))
IDENTITY = KEYS[0]  # actual assignment, used only to create samples and score
PROGRAMS = tuple(product(range(4), repeat=4))
FULL = tuple(p for p in PROGRAMS if len(set(p)) == 4)
ARMS = ("answer", "registers", "equations")
# Fractional tie-break credits, denominator divisible by every possible tie size.
UNIT = 720720
assert all(UNIT % i == 0 for i in range(1, 17))


def trace(p, initial, key):
    x = initial
    result = []
    for opcode in p:
        x = (x + 1, x - 1, ~x, x << 1)[key[opcode]] & 15
        result.append(x)
    return tuple(result)


def check_independently(p, x):
    """Explicit evaluation of all intermediate values with a second implementation."""
    out = []
    for op in p:
        if op == 0:
            x = (x + 1) % 16
        elif op == 1:
            x = (x + 15) % 16
        elif op == 2:
            x = 15 - x
        else:
            x = (2 * x) % 16
        out.append(x)
    return tuple(out)


def candidates(p, initial):
    # A single pass over four instructions. State is not shared between examples.
    true = trace(p, initial, IDENTITY)
    assert true == check_independently(p, initial)
    steps = tuple(trace(p, initial, k) for k in KEYS)
    answer = tuple(i for i, t in enumerate(steps) if t[-1] == true[-1])
    registers = tuple(i for i, t in enumerate(steps) if t == true)
    # The equations explicitly identify the operation applied at each step.
    equations = tuple(i for i in registers if all(KEYS[i][j] == j for j in p))
    assert 0 in equations and set(equations) <= set(registers) <= set(answer)
    return true, (answer, registers, equations)


@lru_cache(None)
def all_outputs(p, x):
    return tuple(trace(p, x, key)[-1] for key in KEYS)


@lru_cache(None)
def score(survivors, p, x):
    values = all_outputs(p, x)
    votes = Counter(values[i] for i in survivors)
    correct = values[0]
    best = max(votes.values())
    ties = sum(v == best for v in votes.values())
    # The mean over all equally likely tie resolutions, not a random draw.
    expected = UNIT // ties if votes[correct] == best else 0
    certain = int(len(votes) == 1)
    assert not certain or expected == UNIT
    return certain, expected


def tests(p, initial):
    if p in FULL:
        yield "new_value", [(p, x) for x in WORDS if x != initial]
        yield "new_order", [(q, initial) for q in FULL if q != p]
        yield "both", [(q, x) for q in FULL if q != p for x in WORDS if x != initial]
    # All transfer programs have all four opcodes, even with partial training.
    yield "full_pool", [(q, x) for q in FULL for x in WORDS if (q, x) != (p, initial)]


def aggregate(hist, survivors, trials):
    h = hist[survivors]
    h[0] += 1
    h[1] += len(trials)
    certain, credit = 0, 0
    for q, x in trials:
        a, b = score(survivors, q, x)
        certain += a
        credit += b
    h[2] += certain
    h[3] += credit
    h[4] += int(5 * certain >= 4 * len(trials))
    return certain, credit


def write(name, records):
    with (HERE / name).open("w", encoding="utf-8", newline="") as file:
        out = DictWriter(file, fieldnames=list(records[0]), lineterminator="\n")
        out.writeheader()
        out.writerows(records)


def main():
    counts = defaultdict(lambda: defaultdict(lambda: [0]*5))
    details = []
    for p in PROGRAMS:
        width = len(set(p))
        for initial in WORDS:
            values, groups = candidates(p, initial)
            for kind, cases in tests(p, initial):
                assert (p, initial) not in cases
                certs = []
                for arm, subset in zip(ARMS, groups):
                    c, v = aggregate(counts[width, kind, arm], subset, cases)
                    certs.append(c)
                    details.append(dict(opcodes="".join(CODE[j] for j in p),
                            distinct=width,initial=initial,registers=" ".join(map(str, values)),
                            test=kind,arm=arm,remaining=len(subset),n=len(cases),
                            certain=c,vote_credit=v,vote_unit=UNIT))
                assert certs[0] <= certs[1] <= certs[2]
    results = []
    for (width, kind, arm), hist in sorted(counts.items()):
        lesson, n, agree, vote, passed = [sum(row[i] for row in hist.values()) for i in range(5)]
        assert lesson == {1:64, 2:1344, 3:2304, 4:384}[width]
        if arm == "equations" and width >= 3:
            assert agree == n
        prob = Fraction(vote, UNIT * n)
        unique = sum(row[0] for subset, row in hist.items() if len(subset) == 1)
        results.append(dict(distinct=width,test=kind,arm=arm,examples=lesson,unique=unique,
            test_pairs=n,unanimous=agree,unanimous_rate=agree/n,ge80_unanimous_examples=passed,
            expected_vote=float(prob),exact_vote=str(prob)))
    for arm in ARMS:
        sub = [r for r in results if r["distinct"] == 4 and r["arm"] == arm]
        for key in ["test_pairs", "unanimous"]:
            pool = next(r[key] for r in sub if r["test"] == "full_pool")
            assert pool == sum(r[key] for r in sub if r["test"] != "full_pool")
        assert sum(Fraction(r["exact_vote"]) * r["test_pairs"] *
                   (-1 if r["test"] == "full_pool" else 1) for r in sub) == 0
    # Equal weight per lesson, even when one assessment has 383 instead of 384 tests.
    mixed = []
    for arm in ARMS:
        rows = [d for d in results if d["test"] == "full_pool" and d["arm"] == arm]
        count = sum(d["examples"] for d in rows)
        assert count == 4096
        fixed = sum(d["examples"]*Fraction(d["unanimous"],d["test_pairs"]) for d in rows)/count
        vote = sum(d["examples"]*Fraction(d["exact_vote"]) for d in rows)/count
        passed = sum(d["ge80_unanimous_examples"] for d in rows)
        mixed.append(dict(arm=arm,examples=count,unanimous_rate=float(fixed),
                          expected_vote=float(vote),ge80_unanimous_examples=passed,
                          exact_rate=str(fixed),exact_vote=str(vote)))
    write("register_mixed.csv",mixed)
    write("register_summary.csv", results)
    write("register_trials.csv", details)
    for r in results:
        print(r["distinct"],r["test"],r["arm"],r["unique"],r["unanimous"],r["test_pairs"],
              round(r["unanimous_rate"]*100, 3),round(r["expected_vote"]*100, 3))


if __name__ == "__main__":
    main()
