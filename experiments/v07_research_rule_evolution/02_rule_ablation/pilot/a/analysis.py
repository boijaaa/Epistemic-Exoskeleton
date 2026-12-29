"""Run from the assigned directory. All differences are percentage points."""
import csv
import gzip
from collections import Counter
from math import hypot, sqrt
from statistics import mean, stdev

policies = ('free', 'cap3', 'plan', 'plan_cap3', 'split_info')
with gzip.open('../../data/observations.csv.gz', 'rt') as source:
    data = list(csv.DictReader(source))
assert len({(r['split'], r['seed'], r['table']) for r in data}) == len(data)


def first_run(trace):
    return next((i for i in range(3, len(trace))
                 if len({q[0] for q in trace[i-3:i+1]}) == 1), None)


def estimate(rows, diffs):
    # Seed-level score for the ratio sum(outcomes) / sum(eligible cases).
    counts, totals = Counter(), Counter()
    for r, d in zip(rows, diffs):
        counts[r['seed']] += 1
        totals[r['seed']] += d
    n, g = len(rows), len(counts)
    delta = sum(totals.values()) / n
    scores = [totals[s] - delta * counts[s] for s in counts]
    se = sqrt(g) * stdev(scores) / n
    equal = mean(totals[s] / counts[s] for s in counts)
    print('  effect counts', sorted(Counter(diffs).items()),
          'equal-seed mean %.5f' % (100*equal), 'row mean & CI', interval(delta, se))
    return delta, se


def interval(d, se):
    return '%.5f [%.5f, %.5f]' % (100*d, 100*(d-1.96*se), 100*(d+1.96*se))


def analyze(rows):
    print('cases', len(rows), 'seeds', len({r['seed'] for r in rows}))
    results = [[int(r[p]) <= 6 for r in rows] for p in policies]
    print('success', [sum(v) for v in results], ['%.5f' % (100*mean(v)) for v in results])
    effects = []
    for j in (0, 2):
        first = Counter()
        diff = [b-a for a, b in zip(results[j], results[j+1])]
        for r, d in zip(rows, diff):
            a, b = [r['trace_'+p].split('|') for p in policies[j:j+2]]
            i = first_run(a)
            assert first_run(b) is None
            if i is None:
                assert a == b and not d
            else:
                assert a[:i] == b[:i] and a[i][0] != b[i][0]
                first[i+1, d] += 1
        print(policies[j], 'diverged', sum(first.values()), 'by (question, gain)', sorted(first.items()))
        effects.append(diff)
    effects.append([b-a for a, b in zip(*effects)])
    print('one-step, two-step, interaction')
    return [estimate(rows, d) for d in effects]


test, transfer = [analyze([r for r in data if r['split'] == s]) for s in ('test', 'transfer')]
print('test minus transfer')
for (a, u), (b, v) in zip(test, transfer):
    print(interval(a-b, hypot(u, v)))
a, b = test[0][0], transfer[0][0]
print('one-step zero crossing, fraction test', -b/(a-b))
u, v = test[0][1], transfer[0][1]
for w in (0.25, 0.5):
    print('share test', w, interval(w*a+(1-w)*b, hypot(w*u, (1-w)*v)))
for group in ('edge', 'middle'):
    print(group)
    analyze([r for r in data if r['split'] == 'test' and r['group'] == group])
