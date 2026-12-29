"""One worked example, 8-bit binary to decimal. Python 3.10+, no dependencies."""
from collections import Counter, defaultdict
from csv import DictWriter
from fractions import Fraction
from itertools import permutations
from math import factorial, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
N = 8
H, M = 1 << N, (1 << N) - 1
MODES = ("answer", "unordered", "subtotal2", "subtotal1", "full")
# Each bit position is assigned one distinct weight from this known set.
WEIGHTS = tuple(1 << j for j in range(N))

def worked(example, mode, weights):
    """Evidence in one pass from low to high bits, including final answer."""
    total = 0
    details = []
    for i, weight in enumerate(weights):
        bit = (example >> i) & 1
        total += bit * weight
        if mode == "unordered" and bit:
            details.append(weight)
        elif mode == "subtotal2" and (i+1) % 2 == 0:
            details.append(total)
        elif mode == "subtotal1":
            details.append(total)
        elif mode == "full":
            details.append(weight)
    if mode == "unordered":
        details.sort()
    return total, tuple(details)

def infer(example, mode, observation):
    """Recover disjoint classes of interchangeable positions and weights.
    The hidden permutation is not an input. Powers of two uniquely decode each subtotal difference.
    """
    total, trace = observation
    groups = []
    if mode == "full":
        groups = [(1 << i, w) for i, w in enumerate(trace)]
    else:
        if mode in ("answer", "unordered"):
            if mode == "unordered":
                assert list(trace) == [w for w in WEIGHTS if total & w]
            chunk = N
            subtotals = (total,)
        else:
            chunk = 2 if mode == "subtotal2" else 1
            subtotals = trace
        last = 0
        for j, v in enumerate(subtotals):
            used = example & (((1 << chunk) - 1) << (j * chunk))
            assert used.bit_count() == (v-last).bit_count()
            if used:
                groups.append((used, v-last))
            last = v
        assert last == total
        if example != M:
            groups.append((M ^ example, M ^ total))
    assert sum(p for p,w in groups) == sum(w for p,w in groups) == M
    assert all(p.bit_count() == w.bit_count() for p,w in groups)
    return groups

def count(groups):
    """On a group of g interchangeable positions, choosing j yields C(g,j)
    equiprobable subsets of weights. The sum of correct probabilities over
    all queries in that group is g+1. Unanimity only for j=0 or j=g.
    Deduct one for the training item. 80% requires the true permutation:
    a nonidentity permutation fixes at most half of all subsets.
    """
    g = [p.bit_count() for p,_ in groups]
    candidates = prod(factorial(s) for s in g)
    fixed = 2**len(g) - 1
    expected = prod(s+1 for s in g) - 1
    assert 0 <= fixed <= expected <= M
    return candidates, fixed, expected

def exact_check():
    # Independent check by full permutation filtering, including a nonstandard truth.
    samples = [44, 173, 254]
    for x in samples:
        correct = WEIGHTS if x != 173 else (8,64,32,16,4,1,2,128)
        observed = {m:worked(x,m,correct) for m in MODES}
        groups = {m:infer(x,m,observed[m]) for m in MODES}
        matched = Counter()
        for p in permutations(WEIGHTS):
            if worked(x,"answer",p)[0] != observed["answer"][0]:
                continue
            for m in MODES:
                keep = worked(x,m,p) == observed[m]
                grouped = all(sum(w for i,w in enumerate(p) if mask>>i&1)==target for mask,target in groups[m])
                assert keep == grouped
                matched[m] += keep
        for m in MODES:
            assert count(groups[m])[0] == matched[m]
    # Verify both transfer metrics independently by enumerating all surviving
    # mappings and each unseen test word for an example with 3 ones.
    x = 44
    obs = {m:worked(x,m,WEIGHTS) for m in MODES}
    fixed = {m:set(range(H))-{x} for m in MODES}
    scores = defaultdict(list)
    for p in permutations(WEIGHTS):
        if worked(x,"answer",p)[0] != x:
            continue
        ok = {q for q in range(H) if q != x and worked(q,"answer",p)[0] == q}
        for m in MODES:
            if worked(x,m,p) == obs[m]:
                scores[m].append(len(ok))
                fixed[m] &= ok
    for m in MODES:
        assert (len(scores[m]),len(fixed[m]),Fraction(sum(scores[m]),len(scores[m]))) == count(infer(x,m,obs[m]))
        assert sum(5*s>=4*M for s in scores[m]) == 1

def save(name, rows):
    with (ROOT/name).open("w",encoding="utf-8",newline="") as f:
        w=DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n")
        w.writeheader();w.writerows(rows)

def main():
    exact_check()
    rows = []
    summary = []
    for m in MODES:
        bymode=[]
        for x in range(H):
            obs=worked(x,m,WEIGHTS)
            groups=infer(x,m,obs)
            n,f,e=count(groups)
            bymode.append(dict(mode=m,example=x,binary=f"{x:08b}",ones=x.bit_count(),
                  visible=" ".join(map(str,obs[1])),answer=obs[0],candidates=n,
                  fixed=f,expected_correct=e,tests=M,ge80_probability=f"1/{n}"))
        rows.extend(bymode)
        fixed=sum(r["fixed"] for r in bymode)
        expected=sum(r["expected_correct"] for r in bymode)
        expected_ge80=sum(Fraction(1,r["candidates"]) for r in bymode)/H
        summary.append(dict(mode=m,examples=H,tests=H*M,unique=sum(r["candidates"]==1 for r in bymode),
                  fixed=fixed,fixed_rate=fixed/(H*M),expected_correct=expected,
                  expected_accuracy=expected/(H*M),ge80_fraction=str(expected_ge80),
                  ge80_probability=float(expected_ge80)))
    save("radix_trials.csv",rows)
    save("radix_summary.csv",summary)
    for r in summary: print(r)
    print("Checks passed.")
if __name__ == "__main__": main()
