"""Independent scoring, cutoff tests and descriptive training diagnostics."""
from experiment import *
from fine import BitForecaster,decide,move,LARMS
from summarize import write,OUT,METRICS
import csv
def phase():
    a=np.stack([np.load(f'fine_raw/strict_fine_{s:02d}_{f}.npz')['trace'] for s in range(8) for f in range(4)])
    a=a.reshape(8,4,4,60,2,17).sum((1,3))
    assert (a[:,:,0,:6]==a[:,:,1,:6]).all()
    assert (a[:,:,:,6]==a[:,:,:,7]+a[:,:,:,8]).all()
    assert (a[:,:,:,7]==a[:,:,:,13]+a[:,:,:,15]).all()
    assert (a[:,:,:,8]==a[:,:,:,14]+a[:,:,:,16]).all()
    rows=[]; d=[]
    for p in range(4):
        for j,arm in enumerate(LARMS):
            for s in range(8):
                t=a[s,p,j]
                rows.append([s,arm,p*60+1,(p+1)*60,*t.tolist()])
        corr=a[:,p,:,13]/a[:,p,:,13:15].sum(-1)
        diff=np.diff(-corr,axis=1).ravel()*100
        samples=np.random.default_rng(552).choice(diff,(20000,8),replace=True).mean(1)
        pooled=a[:,p].sum(0)
        d.append([p*60+1,(p+1)*60,*list(100*pooled[:,13]/pooled[:,13:15].sum(1)),diff.mean(),
                  *np.percentile(samples,[2.5,97.5]),(diff>0).sum(),(corr[:,0]>.5).sum()])
    write(OUT/'local_by_phase.csv','seed arm from to H A solo HA AH transitions disagree teacher_correct teacher_wrong Hout Hflip Aout Aflip Hcorrect Hwrong Acorrect Awrong',rows)
    write(OUT/'local_accuracy.csv','from to H_when_disagree_pct shuffled_pct mean_paired_gap low high seeds_above_shuffle seeds_above_half',d)
    print('Local role diagnostics matched in all phases.')
def bits():
    near,far,folds=data()
    rng=np.random.default_rng(667)
    pair=[Observer(12,False,61),Observer(64,True,73)]
    cals=[BitForecaster(),BitForecaster()]
    for cal in cals:
        cal.feedback(rng.integers(320,size=3300),rng.integers(2,size=(2,3300)))
    y=near[:64]*2.-1
    q=rng.permutation(32)[:16]
    x=y[:,q]
    p,_=move(pair,q,x)
    roles,_,_=decide(cals,p)
    assert set(np.unique(roles))=={0,1,2}
    for t in range(1,17):
        z=x.copy(); z[:,t:]*=-1
        p2,_=move(pair,q,z)
        r2,_,_=decide(cals,p2)
        assert np.array_equal(r2[:t],roles[:t])
    print('No lookahead in 16 prefix tests.')
def recompute(pred,seq,y):
    # Each observer commits to answers to all 32 entries.
    # Overwrite its own 16 observations and compare the completed tables.
    patched=pred.copy()
    for j in range(pred.shape[0]):
        for k in range(2):
            ix=np.arange(len(y))[:,None]
            path=seq[j,k]
            patched[j,k,ix,path]=y[ix,path]
    wrong=np.count_nonzero(patched!=y,axis=-1)
    good=(wrong==0)
    return np.stack([good[:,0],good[:,1],good.all(1),1-wrong[:,0]/16,1-wrong[:,1]/16],axis=-1)
def audit():
    near,far,fold0=data()
    hard=check(near,far)
    ref={}
    for r in csv.DictReader(open(OUT/'by_seed.csv')):
        ref[r['split'],r['method'],r['domain'],r['arm'],int(r['seed'])]=np.array([float(r[m]) for m in METRICS])
    n=0
    for split in ['strict','near']:
        folds=by_function(near) if split=='strict' else fold0
        for method in ['advice','active','common','fine']:
            if split=='near' and method=='fine':continue
            mode='probe' if method in ('active','common') else 'predict'
            names=ARMS+(LARMS if method=='fine' else [])
            for s in range(16 if method=='advice' else 8):
                scores=[]
                for f in range(4):
                    with np.load(f'raw/{split}_{mode}_{s:02d}_{f}.npz') as z:
                        i=int(method=='active')
                        ids=z['ids']
                        assert np.array_equal(ids,np.flatnonzero(folds==f))
                        if split=='strict':
                            assert not (set(map(tuple,near[ids,:16])) & set(map(tuple,near[folds!=f,:16])))
                        y=np.vstack((near[ids],far))
                        v=recompute(np.unpackbits(z['pred'][:,i],axis=-1),z['paths'][:,i],y)
                        if method=='fine':
                            with np.load(f'fine_raw/strict_fine_{s:02d}_{f}.npz') as l:
                                additional=recompute(np.unpackbits(l['pred'],axis=-1),z['paths'][:2,0],y)
                                v=np.concatenate((v,additional))
                        scores.append([v[:,:66].mean(1),v[:,66:].mean(1),v[:,66:][:,hard].mean(1)])
                for i,domain in enumerate(['circuit','xor','hard']):
                    observed=np.mean(scores,axis=0)[i]*100
                    for j,arm in enumerate(names):
                        assert np.allclose(ref[split,method,domain,arm,s],observed[j],rtol=0,atol=1e-9)
                        n+=1
    print(n,'seed-level rows independently reconstructed, including all individual arms.')
if __name__=='__main__':phase();bits();audit()
