"""Additional held-out task. Keep every ordinary output function in one fold."""
from run import *
from analyze import score,groups,write,SCORES,GROUPS
def by_function(near):
    u,idx,count=np.unique(near[:,:16],axis=0,return_inverse=True,return_counts=True)
    sizes=np.zeros(4,int)
    fold=np.zeros(len(u),int)
    for i in np.argsort(-count,kind='stable'):
        a=sizes.argmin()
        fold[i]=a
        sizes[a]+=count[i]
    assert (sizes==66).all() and (np.bincount(fold)==17).all()
    return fold[idx.reshape(-1)]
def work(job):
    return trial(job,grouped=True)
def compute(dest):
    near,_,original=data()
    folds=by_function(near)
    collisions=lambda fs:sum(any((x[:16]==near[fs!=f,:16]).all(1)) for x,f in zip(near,fs))
    assert (collisions(original),collisions(folds))==(230,0)
    vals=[]
    for s in range(SEEDS['main']):
        one=[]
        for fold in range(4):
            with np.load(dest/f'main_{s:02d}_{fold}.npz') as f:
                ids=f['ids']
                assert np.array_equal(ids,np.where(folds==fold)[0])
                q=f['q'][0]
                test=near[ids][:,hidden_cols(q)]
                pred=np.unpackbits(f['pred'][:,0,:,:66],axis=-1)
                one.append(groups(score(pred,test).mean(1)*100))
        vals.append(np.mean(one,axis=0))
    vals=np.array(vals)
    n=len(vals)
    draws=np.random.default_rng(335).integers(n,size=(20000,n))
    rows=[]; diff=[]; seeds=[]
    for i,g in enumerate(GROUPS):
        rows.append(['EE','strict',g]+list(vals[:,i].mean(0)))
        seeds.extend(['EE','strict',g,j]+list(v) for j,v in enumerate(vals[:,i]))
        if g in ['pre','solo','fixedH','fixedA','fixed','block']:
            d=vals[:,GROUPS.index('alt')]-vals[:,i]
            lo,hi=np.percentile(d[draws].mean(1),[2.5,97.5],axis=0)
            for m,sc in enumerate(SCORES):
                diff.append(['EE','strict','alt',g,sc,d[:,m].mean(),lo[m],hi[m],(d[:,:2].min(1)>1e-10).sum()])
        print(g, vals[:,i].mean(0)[:5].round(3))
    write(dest/'mean.csv','layout test arm '+' '.join(SCORES),rows)
    write(dest/'by_seed.csv','layout test arm seed '+' '.join(SCORES),seeds)
    write(dest/'diff.csv','layout test arm control score delta lo hi both_gain_seeds',diff)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',default='strict_results')
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--score-only',action='store_true')
    args=p.parse_args()
    dest=Path(args.out); dest.mkdir(parents=True,exist_ok=True)
    if not args.score_only:
        t=time.monotonic()
        with mp.Pool(args.workers) as pool:
            for tag in pool.imap_unordered(work,[(dest,'main',s,f) for s in range(SEEDS['main']) for f in range(4)]):
                print(tag,round(time.monotonic()-t,2),flush=True)
    compute(dest)
