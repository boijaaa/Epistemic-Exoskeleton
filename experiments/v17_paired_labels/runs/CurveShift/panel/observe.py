"""Partial changes are synthetic, and use only the hypothesized inequality."""
import itertools
import json
from math import log, fsum
import numpy as np
from lab import search
from predict import rows, predict_pair, CUT

with open('input.json') as f:
    data = json.load(f)
positive = []
for i, pair in enumerate(data):
    report = predict_pair(pair)
    lo = report['low']
    if pair[lo]['y'] and not pair[1-lo]['y']:
        positive.append((len(pair[lo]['x']),i,lo))
n,i,lo = max(positive)
L,H = [rows(data[i][j]) for j in [lo,1-lo]]
assert all((p,b,c,d+b*b,e)==row for (p,b,c,d,e),row in zip(L,H))
base = predict_pair(data[i])['states'][lo]
mass = np.array([log(row[0]) for row in L])
increment = 2*base['ell']*mass/mass.sum()
# Exact enumeration at n=11. Predicate is monotone because all increments are positive.
all_masks = np.array(list(itertools.product((0,1),repeat=n)), dtype=np.int8)
R = base['R'] + all_masks @ increment
cross = (R>=CUT)
minimal = cross & np.all((all_masks==0) | (R[:,None]-increment<CUT),axis=1)
# Include all masks of size 0,1,2. Use a reproducible sample of the rest to limit history cost.
rng = np.random.default_rng(1701)
size = all_masks.sum(1)
idx = np.r_[np.flatnonzero(size<=2),rng.choice(np.flatnonzero(size>2),64,replace=False)]
m = all_masks[idx]
def reward(pick,u):
    return minimal[idx[pick]].astype(int)
table,raw,info,columns = search.history(m,17,n=32)
result = dict(pair=i, rows=n, R0=base['R'], deltas=increment.tolist(), 
              total=len(R), crosses=int(cross.sum()), minimal=int(minimal.sum()),
              minimal_masks=all_masks[minimal].tolist(), indices=idx.tolist(),
              sampled=m.tolist(), history=info, informative=columns, runs=[])
print('history', info,flush=True)
for seed in [17,18,19]:
    for col in [0,1,2]:
        model = search.stages(table,raw,reward,seed,col)
        report,seen,preview = search.evaluate(model,table,raw,reward,seed,col)
        result['runs'].append(dict(seed=seed, col=col, stages=model[-1], evaluation=report, preview=preview))
        print(seed,col,*[report[k] for k in ('learned','silent','shuffle','random','smallest_est','asked')],flush=True)
        with open('observations.json','w') as f:
            json.dump(result,f,default=int)
np.savez_compressed('history.npz', table=table,raw=raw)
