"""Reconstructed synthetic valuation test, with pre-existing selectors from v0.16."""
import argparse
from fractions import Fraction
import hashlib
from itertools import product
import json
import math
from pathlib import Path
import random
from statistics import median_low
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check', action='store_true')
parser.add_argument('--engine', type=Path, default=HERE.parents[1] / 'v16_the_invisible_shift' / 'engine')
args = parser.parse_args()
if not __debug__:
    raise SystemExit('Use Python without -O or PYTHONOPTIMIZE.')
sys.dont_write_bytecode = True
root = args.engine.resolve()
sys.path[:0] = [str(root / 'Arise-Feedback'), str(root / 'A1-3115')]
import methods as arise
from selectors_a1 import engines, PAIRS

SEED = 3111720


def make(rng, h, p, ell, e, ns, d, power):
    """Return anonymous observations and a separate label. Not a local field."""
    a, rem = divmod(h * e, 2 * ell)
    assert rem == 0 and d > 0 and power > 0
    rows = []
    for n, j in product(ns, range(1, (ell + 1)//2)):
        m = n * j * j
        positions = [a*m + d*k for k in range(5) if math.comb(m*power, k) % p]
        rng.shuffle(positions)
        rows.append(((e,), tuple(positions), (0,)))
    rng.shuffle(rows)
    return ((e, p, ell), tuple(rows)), h


def train(rng, group):
    h = rng.randint(1, 11)
    p = rng.choice((17, 29, 31))
    ell = rng.choice((7, 11, 13))
    r = rng.randint(1, 4)
    ns = (0, 1, 2, 3)
    if group == 0:
        p, ell, r = 17, 7, 1
    if group == 1:
        h, ell = 6, 7
    if group == 2:
        h, r = 6, 1
    if group == 3:
        ns = (0, 2, 3, 6)
    if group == 4:
        ns = (0, 1, 3, 7, 8)
    return make(rng, h, p, ell, 2*ell*r, ns, rng.randint(1, 9), rng.randint(1, 6))


def hold(rng):
    ell = rng.choice((17, 19, 23, 29))
    p = rng.choice((37, 41, 53, 61))
    h = rng.randint(20, 200)
    e = 2*ell*rng.randint(6, 11)
    ns = [0] + rng.sample(range(1, 16), rng.randint(2, 7))
    while math.gcd(*ns) != 1:
        ns.append(rng.randint(1, 16))
    return make(rng, h, p, ell, e, ns, rng.randint(1, 9), rng.randint(1, 6))


# Learner. Nothing below this point needs the original support parameters.
OPS = {'min': min, 'max': max, 'sum': sum, 'count': len,
       'distinct': lambda x: len(set(x)), 'span': lambda x: max(x)-min(x),
       'median_low': median_low, 'gcd': lambda x: math.gcd(*x)}


def grammar():
    return list(product(range(3), OPS, OPS, product((-1, 0, 1), repeat=3), range(-2, 3)))


def infer(obs, pool):
    scalars, rows = obs
    left, right, ratios = {}, {}, {}
    for c, i, o, powers, z in pool:
        if (c, i) not in left:
            left[c, i] = [OPS[i](row[c]) for row in rows]
        if (c, i, o) not in right:
            right[c, i, o] = OPS[o](left[c, i])
        if (powers, z) not in ratios:
            ratios[powers, z] = math.prod(Fraction(x)**k for x, k in zip(scalars+(2,), powers+(z,)))
        yield right[c, i, o] * ratios[powers, z]


def reward(block, pool):
    return np.array([[x == y for x in infer(obs, pool)] for obs, y in block], dtype=np.int8)


def winners(bits):
    """Use one state, one action per program, and a zero-reward abstention."""
    nobs, n = bits.shape
    arise.S, arise.Q, arise.NONE = 1, n, n
    q = np.tile(np.arange(n+1), nobs)
    y = np.pad(bits, ((0, 0), (0, 1))).reshape(-1)
    winner, _, _, hits = arise.race(np.zeros_like(q), q, y, np.arange(n)[None, :], 0)
    scores = hits[0, 1:]
    assert np.array_equal(scores, bits.sum(axis=0))
    tied = np.flatnonzero(scores == scores.max()).tolist()
    assert int(winner[0]) == (tied[0] if scores.max() > 0 else n)
    return tied, int(scores.max())


def learn():
    rng = random.Random(SEED)
    pool = grammar()
    rng.shuffle(pool)
    anchor = make(rng, 6, 17, 5, 10, (0, 1, 2, 3), 3, 1)
    ties, best = winners(reward([anchor], pool))
    assert len(pool) == 25920 and best == 1
    shortlist = [pool[i] for i in ties]
    pilot = [[train(rng, g) for _ in range(3)] for g in range(5)]
    # Two unmodified selections on the same pilot failures.
    failed = [(reward(b, shortlist) == 0).any(axis=0) for b in pilot]
    counts = tuple(int(x.sum()) for x in failed)
    overlap = tuple(int((failed[i] & failed[j]).sum()) for i, j in PAIRS)
    (linear, joint), _ = engines(len(shortlist), counts, overlap)
    # Neither pilot rewards nor anchor rewards are carried into this race.
    replay = [reward([train(rng, g) for _ in range(3)], shortlist) for g in range(5)]
    order = list(range(len(shortlist)))
    rng.shuffle(order)
    picks, record = {}, {}
    for name, pair in [('joint', joint), ('linear', linear), ('fixed', (0, 1)),
                       ('shuffle', joint), ('anchor_only', ())]:
        if pair:
            bits = np.vstack([replay[j] for j in pair])
            if name == 'shuffle':
                bits = bits[:, order]
            win, hits = winners(bits)
        else:
            win, hits = list(range(len(shortlist))), 1
        picks[name] = shortlist[win[0]]
        record[name] = dict(groups=list(pair), ties=len(win), hits=hits,
                            chosen=picks[name], trials=3*len(pair) if pair else 1)
    return picks, dict(seed=SEED, candidates=len(pool), anchor_ties=len(shortlist),
                       pilot_eliminated=counts, pair_overlap=overlap, fit=record)


def score():
    picks, result = learn()
    rng = random.Random(SEED + 1)
    held = [hold(rng) for _ in range(250)]
    assert len(set(x for x, _ in held)) == len(held)
    for name, f in picks.items():
        result['fit'][name]['correct'] = int(reward(held, [f]).sum())
    result['held'] = len(held)
    # Move the support column after training. Do not change the labels or the scalar input.
    swap = [((s, tuple((b, a, c) for a, b, c in rows)), y) for (s, rows), y in held]
    result['swapped_without_retraining'] = int(reward(swap, [picks['joint']]).sum())
    x, hx = make(random.Random(83), 6, 13, 5, 10, (0, 2, 4, 6), 7, 1)
    y, hy = make(random.Random(83), 12, 13, 5, 10, (0, 1, 2, 3), 7, 2)
    assert x == y and hx != hy
    result['collision'] = dict(labels=[hx, hy], same_observation=x == y,
                               prediction=str(next(infer(x, [picks['joint']]))))
    result['source_sha256'] = {name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                               for name in ('Arise-Feedback/methods.py', 'A1-3115/selectors_a1.py')}
    return json.dumps(result, sort_keys=True, indent=2) + '\n'


if __name__ == '__main__':
    output = score()
    if args.check:
        if output.encode() != (HERE / 'result.json').read_bytes():
            raise SystemExit('Result changed')
        print('valuation OK')
    else:
        print(output, end='')
