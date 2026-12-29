"""Reproduce with: python run.py then python analyze.py and python check.py."""
import os, gzip, io, json, csv, hashlib, sys
from pathlib import Path
from multiprocessing import get_context
from contextlib import contextmanager
from itertools import chain
from collections import Counter
from engine import *
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
OUT=Path('results')
OUT.mkdir(exist_ok=True)
WORKERS=int(os.environ.get('JOBS','7'))
models={}
@contextmanager
def compressed(path):
    with gzip.GzipFile(str(path),mode='wb',compresslevel=5,mtime=0) as f:
        with io.TextIOWrapper(f,encoding='utf-8',newline='') as ft:
            yield csv.writer(ft,lineterminator='\n')

def worker(args):
    split,seed=args
    rows=[]
    training=split=='train'
    policies=['free'] if training else SCHEDULES if split=='select' else POLICIES
    for table,group,truth,first,pool in generate(split,seed):
        if group=='monotone' and split in ['train','select']: continue
        early,scores,lessons,fork=play(truth,first,pool,policies,models,training)
        if training:
            rows.extend([[seed,table]+lesson for lesson in lessons])
            continue
        hs=[scores[p][1] for p in policies] if not early else [() for p in policies]
        hits=''.join(str(scores[p][0]) for p in policies) if not early else '1'*len(policies)
        if group=='monotone': assert not early and '1' not in hits
        assert len({z[0] for z in hs if z})<=1 or split!='select' and len({z[0] for p,z in zip(policies,hs) if z and not p.startswith('strict')})<=1
        if fork: fork=(fork[0],int(fork[1]),*fork[2:])
        rows.append([split,seed,table,group,int(early),hits,*(fork or ('',)*5),*(trace(h) for h in hs)])
    return rows

def dispatch(jobs,output,header):
    ctx=get_context('fork' if sys.platform.startswith('linux') else 'spawn')
    with ctx.Pool(WORKERS, initializer=init, initargs=(models,)) as pool, compressed(OUT/output) as f:
        f.writerow(header)
        for it,rows in enumerate(pool.imap(worker,jobs,chunksize=1)):
            f.writerows(rows)
            if it%1000==0 or it in (31,63,127):
                print(output,it+1,flush=True)

def init(m):
    global models
    models=m
    stock()

def train():
    from sklearn.tree import DecisionTreeRegressor,export_text
    import numpy as np
    data=np.loadtxt(OUT/'training.csv.gz',delimiter=',',skiprows=1)
    for name,features in [('learn',FEATURES),('clock',FEATURES[:2])]:
        X=data[:,2:2+len(features)]
        y=data[:,-1]
        t=DecisionTreeRegressor(max_depth=5,min_samples_leaf=120,random_state=17).fit(X,y)
        tree=t.tree_
        models[name]={'feature':tree.feature.tolist(),'threshold':tree.threshold.tolist(),
                      'left':tree.children_left.tolist(),'right':tree.children_right.tolist(),
                      'value':tree.value[:,0,0].tolist()}
        (OUT/(name+'.txt')).write_text(export_text(t,feature_names=features,decimals=5))
    (OUT/'models.json').write_text(json.dumps(models,indent=1)+'\n')

def main():
    for row in Path('plan.sha256').read_text().splitlines():
        digest,filename=row.split()
        assert hashlib.sha256(Path(filename).read_bytes()).hexdigest()==digest
    assert stock()[0]==12506
    header=['split','seed','table','group','initial','hits','fork_step','fork_new','votes_free','votes_cap','nleft']
    dispatch([('train',s) for s in range(10000,10064)],'training.csv.gz',['seed','table']+FEATURES+['stay','switch','delta'])
    train()
    dispatch([('select',s) for s in range(20000,20032)],'selection.csv.gz',header+SCHEDULES)
    with gzip.open(OUT/'selection.csv.gz','rt') as f:
        d=[r for r in csv.DictReader(f) if r['initial']=='0']
    keys=[sum(int(r['hits'][j]) for r in d) for j in range(32)]
    (OUT/'selected.json').write_text(json.dumps({'chosen':SCHEDULES[keys.index(max(keys))],'successes':keys,'n':len(d)},indent=1)+'\n')
    jobs=[('test',s) for s in range(30000,30128)]+[('transfer',s) for s in range(40000,48192)]
    dispatch(jobs,'traces.csv.gz',header+POLICIES)

if __name__=='__main__': main()
