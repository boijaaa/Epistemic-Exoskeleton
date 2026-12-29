"""Run in this directory, Python 3.12. Values printed in percentage points."""
import csv, gzip, itertools, math, random, statistics
from collections import Counter, defaultdict

policies = 'free cap3 plan plan_cap3 split_info'.split()
z = statistics.NormalDist().inv_cdf(1 - .025/6)
def read():
    seen = set()
    with gzip.open('../../data/observations.csv.gz', 'rt') as f:
        for r in csv.DictReader(f):
            key = r['split'], int(r['seed']), int(r['table'])
            assert key not in seen and key[0] in ('test','transfer')
            seen.add(key)
            q = [int(r[p]) for p in policies]
            traces = [r['trace_'+p].split('|') for p in policies]
            for t,seq in zip(q,traces):
                assert 1 <= t <= 7 and len(seq)==min(t,6)
                assert all(v[0] in 'HL' and v[-1] in '01' for v in seq)
            changed = []
            for j in (0,2):
                x,y = traces[j:j+2]
                assert all(len(list(g))<=3 for _,g in itertools.groupby(v[0] for v in y))
                first = next((i for i,(a,b) in enumerate(zip(x,y)) if a!=b), None)
                if first is None:
                    assert x==y and q[j]==q[j+1]
                else:
                    assert first>=3 and len(set(v[0] for v in x[first-3:first+1]))==1
                    assert x[first][0]!=y[first][0]
                changed.append(0 if first is None else first+1)
            s = [int(t<=6) for t in q]
            a,b = s[1]-s[0],s[3]-s[2]
            yield key[0],key[1],r['group'],s,(a,b,b-a),changed

def estimate(name, sample):
    clusters = defaultdict(list)
    for _,seed,_,_,vals,_ in sample:
        clusters[seed].append(vals)
    k,n = len(clusters),len(sample)
    print(name, n, k, 'successes', [sum(v) for v in zip(*(r[3] for r in sample))])
    effects = []
    for i in range(3):
        if i < 2:
            print('first divergence',Counter(r[5][i] for r in sample),
                  'max gains on changed traces',sum(bool(r[5][i]) and not r[3][2*i] for r in sample))
        vals = [r[4][i] for r in sample]
        totals = [(sum(v[i] for v in c),len(c)) for c in clusters.values()]
        d = sum(vals)/n
        se = math.sqrt(k/(k-1)*sum((s-m*d)**2 for s,m in totals))/n
        eq = statistics.mean(s/m for s,m in totals)
        print(Counter(vals),'effect, simultaneous bounds, equal seed',*[round(100*x,5) for x in (d,d-z*se,d+z*se,eq)])
        effects.append((d,se))
        if name=='test' and i==1:  # Check normal approximation at borderline endpoint.
            rng = random.Random(3021)
            boot = []
            for _ in range(24000):
                nums,ns = zip(*rng.choices(totals,k=k))
                boot.append(100*sum(nums)/sum(ns))
            boot.sort()
            print('seed bootstrap percentiles at 0.025/6 and 1-0.025/6',boot[99],boot[-101])
    return effects

data = list(read())
T,U = [estimate(s,[r for r in data if r[0]==s]) for s in ('test','transfer')]
for g in ('edge','middle'):
    estimate(g,[r for r in data if r[2]==g])
for (a,s),(b,t) in zip(T,U):
    w = 1.96*math.hypot(s,t)
    print('test minus transfer, unadjusted 95% bounds',*(100*x for x in (a-b,a-b-w,a-b+w)))
    if a*b<0:
        print('test share at zero',b/(b-a), 'share ensuring positive lower bound', (z*t-b)/(a-z*s-b+z*t))

# Experiment log. Inspecting 20 cases exposed a false assumption that H*.0 or
# L*.1 always ends the search (test 80000, table 32). Use recorded stop codes.
# Checked corrected traces on 20 rows, seed%10==0, then all rows. No violations.
# Final pipeline smoke (seed%60==0, 288/92 rows) then subset (seed%10==0,
# 1536/543) passed. Effects in pp (test A/B, transfer A/B) +.69/0,0/+1.09
# then +.52/-.26,-.18/-.55. Subsets are diagnostics only. Full run in report.
# Full equal seed weighting in test: +.615, -.166, -.782 (same signs).
# Test edge/middle net gains: +96/+6, -1/-20. Unadjusted test-transfer
# contrasts +.931, +.287, -.645 pp are exploratory. Recheck under deployment mix.
