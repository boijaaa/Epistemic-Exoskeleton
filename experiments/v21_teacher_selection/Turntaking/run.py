"""Repeated matched four-fold evaluation. python run.py --workers 6"""
import os
for k in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS']:
    os.environ[k]='1'
from pathlib import Path
import argparse, copy, time, json, multiprocessing as mp
import numpy as np
from tasks import data,layout,make_inputs,hidden_cols
from model import Observer,step
from check_circuits import check
WARM,LESSONS,BATCH=64,240,64
ARMS=['pre','solo','fixedH','fixedA','altH','altA','blockH','blockA']
# H is a limited-memory proxy. A is a larger network retaining the visible rows.
CONFIG={'main':(12,.40),'mem24':(24,.40),'soft20':(12,.20)}
SEEDS={'main':16,'mem24':8,'soft20':8}
def role(arm,i):
    assert 0<=i<LESSONS and arm in ARMS[1:]
    if arm=='solo': return '-'
    start=arm[-1]
    swap=(i%2==1 if arm.startswith('alt') else i>=LESSONS//2 if arm.startswith('block') else False)
    return ('A' if start=='H' else 'H') if swap else start

def schedule(seed,fold,train):
    rng=np.random.default_rng([1193,seed,fold])
    # Generate the curriculum before any model is initialized. All arms share it.
    orders=np.array([layout(train,rng) for _ in range(WARM+LESSONS+1)])
    random_test=rng.permutation(32)[:16]
    batches=rng.integers(len(train),size=(WARM+LESSONS,BATCH))
    assert not (orders[:-1]==orders[-1]).all(axis=1).any()
    return orders,batches,random_test

def evaluate(net,q,visible):
    # No target labels or other observer in scope.
    return (net.predict(q,visible)[:,hidden_cols(q)]>=0).astype(np.uint8)

def trial(args,grouped=False):
    out,config,seed,fold=args
    near,far,folds=data()
    if grouped:
        from strict import by_function
        folds=by_function(near)
    hard=check(near,far)
    ids=np.where(folds==fold)[0]
    train=near[folds!=fold]
    orders,indices,random_test=schedule(seed,fold,train)
    n,weight=CONFIG[config]
    train=train*2.-1
    initial=[Observer(n,False,[71,seed,fold]),Observer(64,True,[83,seed,fold])]
    def lesson(pair,i,who):
        step(pair,orders[i],train[indices[i]],who,weight)
    for i in range(WARM): lesson(initial,i,'-')
    test=np.vstack([near[ids],far])
    testq=np.stack([orders[-1],random_test])
    preds=[]
    snapshots={}
    for arm in ARMS:
        pair=copy.deepcopy(initial)
        if arm!='pre':
            for i in range(LESSONS):
                lesson(pair,WARM+i,role(arm,i))
        assert all(o.t==(WARM if arm=='pre' else WARM+LESSONS) for o in pair)
        if seed==fold==0 and config=='main':
            for who,net in zip('HA',pair):
                for k in ('w','v'): snapshots[arm+who+k]=getattr(net,k)
        obs=[]
        for q in testq:
            x=make_inputs(test,q)*2.-1
            obs.append([evaluate(o,q,x.copy()) for o in pair])
        preds.append(obs)
    # Predictions saved independently from hidden targets for audit.
    preds=np.array(preds,dtype=np.uint8)
    assert preds.shape==(len(ARMS),2,2,186,16)
    tag=f'{config}_{seed:02d}_{fold}'
    np.savez_compressed(Path(out)/(tag+'.npz'),pred=np.packbits(preds,axis=-1),q=testq,ids=ids,
                        train_orders=orders[:-1],batches=indices.astype('u1'))
    if snapshots: np.savez_compressed(Path(out)/'example_weights.npz',**snapshots)
    return tag

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out',default='results')
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--config',choices=list(CONFIG)+['all'],default='all')
    p.add_argument('--smoke',action='store_true')
    a=p.parse_args()
    dest=Path(a.out)
    dest.mkdir(parents=True,exist_ok=True)
    jobs=[(str(dest),c,s,f) for c in CONFIG if a.config in (c,'all')
          for s in range(SEEDS[c]) for f in range(4)]
    if a.smoke:jobs=jobs[:1]
    t=time.monotonic()
    with mp.Pool(a.workers) as pool:
        for j,tag in enumerate(pool.imap_unordered(trial,jobs),1):
            print(f'{j}/{len(jobs)}  {tag}  {time.monotonic()-t:.1f}s',flush=True)
if __name__=='__main__':main()
