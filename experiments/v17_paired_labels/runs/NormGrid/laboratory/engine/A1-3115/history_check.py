"""Aion–Kairos v0.7「$A1」追加検査。Python 3.10 以上、標準ライブラリのみ。
python history_check.py
出力はスクリプトの隣の history_results.csv と history_pairs.csv です。

設計の出典
https://github.com/boijaaa/Aion-Kairos/tree/187f2b3a8bfa578cc3fcf143ed82a83b69c5db68/v0.7/mixed-reference
why.py と同じ抽選順で最初の 5 案を作り、全て棄却した回だけで追加の 3 案を比較します。
"""

import csv
import random
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
from statistics import mean, stdev

HERE = Path(__file__).resolve().parent
PARTS = list(product(combinations(range(4), 2), combinations(range(5), 2),
                     product((0, 1), repeat=3)))
EVERY = range(len(PARTS))


def circuit(parts):
    a, b, ops = parts
    f, g, h = [(min, max)[code] for code in ops]
    values, sensitivity = [], []
    for x in product((0, 1), repeat=4):
        z = f(x[a[0]], x[a[1]])

        def output(mid, flip_second=False):
            y = x + (mid,)
            return h(mid, g(y[b[0]], y[b[1]]) ^ flip_second)

        value = output(z)
        values.append(value)
        sensitivity.append(int(value != output(1 - z) or value != output(z, True)))
    return tuple(values + sensitivity)


def distance(a, b):
    return sum(x != y for x, y in zip(a, b))


def edits(a, b):
    return sum(2 - len(set(a[k]).intersection(b[k])) for k in (0, 1)) + distance(a[2], b[2])


ANS = list(map(circuit, PARTS))
assert len(ANS) == 480 and len(set(ANS)) == 264
COMMON = list(map(Counter, zip(*ANS)))
INFORMATIVE = [q for q, counts in enumerate(COMMON) if len(counts) == 2]
APART = [[distance(x, y) for y in ANS] for x in ANS]
EDITS = [[edits(x, y) for y in PARTS] for x in PARTS]


def conspicuous(proposal, hypothetical, previous):
    # All tied feedback choices are allowed. Unused matches have priority.
    matches = [q for q in INFORMATIVE if ANS[proposal][q] == ANS[hypothetical][q]]
    eligible = [q for q in matches if q not in previous] or matches
    counts = {q: COMMON[q][ANS[proposal][q]] for q in eligible}
    low = min(counts.values())
    return [q for q in eligible if counts[q] == low]


def scenarios(n):
    rng = random.Random(78)
    for _ in range(n):
        target, centre = rng.randrange(480), rng.randrange(480)
        nearby = sorted(EVERY, key=lambda j: (APART[centre][j], rng.random()))[:240]
        first = rng.choice(nearby)
        for kind in ('alike', 'scattered'):
            five = [first]
            while len(five) < 5:
                rejected = {ANS[p] for p in five}
                rest = [j for j in nearby if ANS[j] not in rejected]

                def rank(j):
                    d = APART[first][j] if kind == 'alike' else -min(APART[p][j] for p in five)
                    return d, rng.random()

                five.append(min(rest, key=rank))
            rng.shuffle(five)
            if ANS[target] in {ANS[p] for p in five}:
                continue
            told = []
            for p in five:
                told.append(rng.choice(conspicuous(p, target, told)))
            yield kind, target, five, told


def narrow(pool, p, q, previous, replay):
    # No access to the hidden target. Only the proposal, its rejection and
    # the indicated matching index are observed, plus the known feedback rule.
    return [j for j in pool if ANS[j] != ANS[p] and ANS[j][q] == ANS[p][q]
            and (not replay or q in conspicuous(p, j, previous))]


def choose(pool, seen, style, u):
    choices = pool
    if style != 'any':
        matrix = EDITS if style == 'wiring_far' else APART
        scores = {j: sum(matrix[p][j] for p in seen) for j in pool}
        best = (min if style == 'near' else max)(scores.values())
        choices = [j for j in pool if scores[j] == best]
    return choices[int(u * len(choices))]


def search(target, five, pool, qs, style, replay, draws):
    seen, told = five.copy(), qs.copy()
    for u, v in draws:
        p = choose(pool, seen, style, u)
        if ANS[p] == ANS[target]:
            return 1
        if len(seen) == 7:
            break
        feedback = conspicuous(p, target, told)
        q = feedback[int(len(feedback) * v)]
        pool = narrow(pool, p, q, told, replay)
        assert target in pool
        seen.append(p)
        told.append(q)
    return 0


def main():
    rng = random.Random(1227)
    groups = {k: defaultdict(list) for k in ('alike', 'scattered')}
    for kind, target, five, told in scenarios(2500):
        rejected = {ANS[p] for p in five}
        fits = [j for j in EVERY if ANS[j] not in rejected
                and all(ANS[j][q] == ANS[p][q] for p, q in zip(five, told))]
        possible = fits
        for i, (p, q) in enumerate(zip(five, told)):
            possible = narrow(possible, p, q, told[:i], True)
        assert target in possible
        d = groups[kind]
        d['fraction'].append(len(possible) / len(fits))
        draws = [(rng.random(), rng.random()) for _ in range(3)]
        for replay, pool in [(False, fits), (True, possible)]:
            d['unique', replay].append(int(len({ANS[j] for j in pool}) == 1))
            for style in ('any', 'near', 'far', 'wiring_far'):
                d[style, replay].append(search(target, five, pool, told, style, replay, draws))

    with (HERE / 'history_results.csv').open('w', encoding='utf-8', newline='') as summary, \
         (HERE / 'history_pairs.csv').open('w', encoding='utf-8', newline='') as contrasts:
        results, paired = csv.writer(summary), csv.writer(contrasts)
        results.writerow(['five', 'filter', 'measure', 'n', 'count', 'pct'])
        paired.writerow(['five', 'first', 'second', 'n', 'first_only', 'second_only',
                         'difference_pp', 'approx_95_low_pp', 'approx_95_high_pp'])
        for kind, d in groups.items():
            n = len(d['fraction'])
            reference = (2414, 38.26) if kind == 'alike' else (2443, 40.75)
            assert (n, round(100 * mean(d['fraction']), 2)) == reference
            print(kind, 'mean fraction still possible (%)', round(100 * mean(d['fraction']), 4))
            for key, s in d.items():
                if key == 'fraction':
                    continue
                style, replay = key
                results.writerow([kind, 'replay' if replay else 'match', style, n, sum(s),
                                  round(100 * mean(s), 4)])
            for a, b in [(('any', True), ('any', False)),
                         (('wiring_far', True), ('any', True)),
                         (('wiring_far', False), ('any', False)),
                         (('near', True), ('far', True))]:
                diffs = [x - y for x, y in zip(d[a], d[b])]
                delta, radius = 100 * mean(diffs), 196 * stdev(diffs) / n ** 0.5

                def label(k):
                    return ('replay/' if k[1] else 'match/') + k[0]

                paired.writerow([kind, label(a), label(b), n, diffs.count(1), diffs.count(-1),
                                 *[round(x, 4) for x in (delta, delta - radius, delta + radius)]])


if __name__ == '__main__':
    main()
