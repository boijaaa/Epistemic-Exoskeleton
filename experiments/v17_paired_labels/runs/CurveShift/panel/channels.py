"""Untargeted search over all nonempty column subsets; no field names or guessed equations."""
import json, itertools
import numpy as np
from lab import search
from fractions import Fraction
from collections import Counter
from pathlib import Path
def read(p): return json.loads(Path(p).read_text())
train=read('input.json')
width=len(train[0][0]['x'][0])
masks=np.array(list(itertools.product((0,1),repeat=width))[1:],dtype=np.int8)
def scores(dataset):
    a=[(u['x'],v['x']) for u,v in dataset if u['y']!=v['y']]
    # Suppress row order. Never tell the chooser which positions moved.
    def projection(state,cols):
        return sorted(tuple(row[j] for j in cols) for row in state)
    out=[]
    for mask in masks:
        cols=np.flatnonzero(mask)
        hits=sum(projection(u,cols)!=projection(v,cols) for u,v in a)
        out.append(hits/len(a)/len(cols))
    return np.array(out),len(a)
train_score,flips=scores(train)
table,raw,history,features=search.history(masks,1907,n=40)
assert features==list(range(width))
def reward(ids,u):return u<train_score[ids]
def fit():
    return [(seed,col,search.stages(table,raw,reward,seed,col))
        for seed in [304,305,306] for col in [0,1,2]]
def evaluate(models,held):
    score,n=scores(held)
    all_runs=[]
    for seed,col,model in models:
        picks=[]
        def observe(ids,u):
            picks.append(ids)
            return u<score[ids]
        report,_,_=search.evaluate(model,table,raw,observe,seed,col,n=50000)
        vals={}
        for key,ids in zip(['learned','silent','shuffle','random','smallest_est'],picks,strict=True):
            freq=Counter(ids.tolist())
            vals[key]={'utility':float(score[ids].mean()),'most_chosen':[np.flatnonzero(masks[freq.most_common(1)[0][0]]).tolist()],
                'singleton_counts':[sum(freq[i] for i,m in enumerate(masks) if sum(m)==1 and m[j]) for j in range(width)]}
        all_runs.append(dict(seed=seed,col=col,policy=report['policy'],asked=report['asked'],results=vals))
    return dict(held_flips=n,runs=all_runs)
models=fit()
out=evaluate(models,read('../data/reserve.json'))
out.update(dev_flips=flips,masks=masks.tolist(),dev_score=train_score.tolist(),history=history)
for col in [0,1,2]:
    rs=[r for r in out['runs'] if r['col']==col]
    print(col, {k:round(np.mean([r['results'][k]['utility'] for r in rs]),6) for k in rs[0]['results']})
    print([r['policy'] for r in rs])
    print(np.sum([r['results']['learned']['singleton_counts'] for r in rs],axis=0))
Path('../logs/channels.json').write_text(json.dumps(out,indent=2,default=int)+'\n')
