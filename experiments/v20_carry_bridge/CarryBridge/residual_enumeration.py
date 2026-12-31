"""Exhaustive finite test, independent residuals only. No curve data are used."""
from itertools import product, combinations
from collections import Counter, defaultdict
import json

sites = tuple(range(4))
vectors = list(product(range(4), repeat=len(sites)))
masks = [s for k in range(5) for s in combinations(sites, k)]
baseline = 4   # one known unit per site
counts, sizes, groups = Counter(), Counter(), Counter()
for d in range(13):
    truth = {x:sum(1+t for t in x) >= baseline+d for x in vectors}
    best = dict.fromkeys(vectors)
    for s in masks:
        bucket = defaultdict(list)
        for x in vectors:
            bucket[tuple(x[i] for i in s)].append(x)
        for view, xs in bucket.items():
            results = {truth[x] for x in xs}
            forced = results == {True}
            assert forced == (sum(view) >= d)
            if d:
                outcome = 'yes' if forced else 'no' if results == {False} else 'mixed'
                groups['all_'+outcome] += 1
                if not s: groups['empty_'+outcome] += 1
                if len(s)==4: groups['full_'+outcome] += 1
            if forced:
                for x in xs:
                    if best[x] is None: best[x] = len(s)
    for x in vectors:
        ordered = sorted(x,reverse=True)
        predicted = next((k for k in range(5) if sum(ordered[:k]) >= d),None)
        assert predicted==best[x] and truth[x]==(predicted is not None)
        if d==0:
            assert predicted==0
            counts['d_zero']+=1
        elif truth[x]:
            counts['d_positive_yes']+=1
            sizes[predicted]+=1
        else: counts['d_positive_no']+=1
    if d==5:
        assert best[(3,2,0,0)]==2 and best[(3,1,0,0)] is None
print(json.dumps(dict(cases=counts,positive_yes_minimum=sizes,positive_groups=groups),indent=2,sort_keys=True))
