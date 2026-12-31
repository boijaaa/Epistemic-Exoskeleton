"""Independent audit. Run with python gate_audit.py from the unpacked project.
Only the published circuit stimuli are read. The full 16^4 assignments to
the four observed symbols are enumerated, not the learner's generated gates.
No recorded correct labels enter query selection. The audit simulates the
oracle by reading one selected bit from the study bank, never a test label.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
# Gate meanings are strings of outputs at 00,01,10,11 in that order.
OPS = tuple(f'{i:04b}' for i in range(16))
TWO = {(a,b): ''.join(b[2*int(v):2*int(v)+2] for v in a)
       for a,b in product(OPS,repeat=2)}
THREE = {(a,b,c): ''.join(c[int(x+y,2)] for x in a for y in b)
         for a,b,c in product(OPS,repeat=3)}
PAIRS = tuple(permutations(range(4),2))
TRIPLES = tuple(permutations(range(4),3))


def index():
    """Each bit represents a full assignment; each lookup selects all matches."""
    raw = {ij:{} for ij in PAIRS}
    for i, assignment in enumerate(product(OPS, repeat=4)):
        byte, bit = i//8, 1 << (i%8)
        for a,b in PAIRS:
            t = TWO[assignment[a],assignment[b]]
            pool = raw[a,b]
            if t not in pool:
                pool[t] = bytearray(65536//8)
            pool[t][byte] |= bit
    return {ij:{t:int.from_bytes(x,'little') for t,x in tables.items()}
            for ij,tables in raw.items()}


def unpack(mask):
    while mask:
        u = mask & -mask
        mask ^= u
        yield tuple(OPS[int(i,16)] for i in f'{u.bit_length()-1:04x}')


def choose(candidates, edges):
    """Maximize smaller group size. Ties prefer the lowest pair and row."""
    gain = 0
    result = None
    for a,b in edges:
        strings = [TWO[g[a],g[b]] for g in candidates]
        for row,col in enumerate(zip(*strings)):
            split = min(col.count('0'), col.count('1'))
            if split > gain:
                gain = split
                result = ((a,b), row)
    return result


def random_row_counts(models, available, codes, study, hist):
    """Integrate over a uniformly chosen new row without drawing random numbers."""
    memo = {}
    for a,b in available:
        for row in range(8):
            answer = study[codes[a,b]][row]
            survives = tuple(m for m in models if TWO[m[a],m[b]][row]==answer)
            assert survives
            if survives not in memo:
                memo[survives] = sum(len({THREE[m[i],m[j],m[k]] for m in survives})==1
                                     for i,j,k in TRIPLES)
            hist[memo[survives]] += 1


def random_audit():
    """Uniform one-bit control. Return aggregate counts over all possible row choices."""
    return _run(True)


def audit():
    """Active one-bit queries. Return the four successive rounds."""
    return _run(False)


def _run(random_control):
    bank = json.loads((HERE/'source/kosen/stimuli.json').read_text(encoding='utf-8'))
    study = bank['study']
    lookup = index()
    random_hist = Counter()
    hist = [Counter() for _ in range(4)]
    starts = [Counter() for _ in range(4)]
    fixed = [Counter() for _ in range(4)]
    stuck = [0]*4
    chosen = [0]*4
    for paper in combinations(sorted(study),3):
        letters = sorted(set(''.join(paper)))
        if len(letters) != 4:
            continue
        codes = {pair: ''.join(letters[i] for i in pair) for pair in PAIRS}
        available = [pair for pair in PAIRS if codes[pair] not in paper]
        assert len(available)==9
        mask = (1<<65536)-1
        for key in paper:
            pair = tuple(letters.index(ch) for ch in key)
            mask &= lookup[pair][study[key]]
        models = list(unpack(mask))
        if random_control:
            random_row_counts(models,available,codes,study,random_hist)
        requested = set()
        for q in range(4):
            assert models, (paper,q)
            hist[q][len(models)] += 1
            # Predictions on held-out circuits do not enter choose().
            score = first = 0
            for a,b,c in TRIPLES:
                first += len({m[a] for m in models})==1
                preds = {THREE[m[a],m[b],m[c]] for m in models}
                key = letters[a]+letters[b]+letters[c]
                assert bank['test'][key] in preds
                score += len(preds)==1
            starts[q][first] += 1
            fixed[q][score] += 1
            if len(models)==1:
                continue
            request = choose(models,available)
            if request is None:
                stuck[q] += 1
                continue
            if q==3:
                continue
            assert request not in requested
            requested.add(request)
            chosen[q] += 1
            (a,b),row = request
            answer = study[codes[a,b]][row]
            models = [m for m in models if TWO[m[a],m[b]][row]==answer]
    result = []
    for q in range(4):
        n = sum(hist[q].values())
        assert n == 2100 == sum(fixed[q].values())
        result.append(dict(bits=q,sets=n,candidates=dict(sorted(hist[q].items())),
                           fixed_dist=dict(sorted(fixed[q].items())),
                           fixed_full=fixed[q][24],
                           fixed_ge80=sum(v for k,v in fixed[q].items() if k>=20),
                           fixed_count=sum(k*v for k,v in fixed[q].items()),
                           first_count=sum(k*v for k,v in starts[q].items()),
                           test_count=24*n,unanswerable=stuck[q],
                           queries_for_next_round=chosen[q]))
    if random_control:
        assert sum(random_hist.values()) == 2100*72
        return dict(set_row_draws=2100*72, fixed_dist=dict(sorted(random_hist.items())),
                    fixed_full=random_hist[24], fixed_count=sum(k*v for k,v in random_hist.items()),
                    test_count=2100*72*24)
    return result


if __name__=='__main__':
    import argparse
    p = argparse.ArgumentParser()
    p.add_argument('--random-control',action='store_true',
                   help='Report the uniform one-bit control over all 72 choices per paper.')
    print(json.dumps(random_audit() if p.parse_args().random_control else audit(),indent=2))
