"""Score saved answers without retraining. Differences are percentage points."""
from run import ARMS,SEEDS,CONFIG,Path,np
from tasks import data,hidden_cols
from check_circuits import check
import csv,sys
SCORES=['H','A','both','Hbit','Abit','Honly','Aonly','neither']
GROUPS=['pre','solo','fixedH','fixedA','altH','altA','blockH','blockA','alt','block','fixed']
PAIRS=[('alt',k) for k in ('pre','solo','fixedH','fixedA','fixed','block')]+[('altH','altA'),('altH','blockH'),('altA','blockA'),('solo','pre')]
def write(file,keys,rows):
    with file.open('w',encoding='utf-8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(keys.split())
        w.writerows(rows)

def score(pred,truth):
    # arm, person, problem, bit
    ok=(pred==truth[None,None,:,:])
    full=ok.all(-1)
    h,a=full[:,0,:],full[:,1,:]
    cols=[h,a,h&a,ok[:,0,:,:].mean(-1),ok[:,1,:,:].mean(-1),h&~a,~h&a,~(h|a)]
    raw=np.stack(cols,axis=-1)
    assert (raw[:,:,[2,5,6,7]].sum(axis=2)==1).all()
    return raw
def groups(matrix):
    d=dict(zip(ARMS,matrix))
    for k in ('alt','block','fixed'):
        d[k]=(d[k+'H']+d[k+'A'])/2
    return np.array([d[g] for g in GROUPS])
def table(root,config):
    near,far,folds=data()
    hard=check(near,far)
    all_scores=[]
    for seed in range(SEEDS[config]):
        vals=[]
        for fold in range(4):
            with np.load(root/f'{config}_{seed:02d}_{fold}.npz') as f:
                ids=f['ids']
                assert np.array_equal(ids,np.where(folds==fold)[0])
                test=np.vstack((near[ids],far))
                scores=[]
                for k,q in enumerate(f['q']):
                    truth=test[:,hidden_cols(q)]
                    pred=np.unpackbits(f['pred'][:,k],axis=-1)
                    raw=score(pred,truth)
                    slices=[raw[:,:66],raw[:,66:],raw[:,66:][:,hard]]
                    scores.append([groups(s.mean(1)*100) for s in slices])
                vals.append(scores)
        all_scores.append(np.mean(vals,axis=0))
    return np.array(all_scores) # seed, layout, dataset, arm, score
def report(root):
    seeds=[]; summary=[]; diffs=[]
    for conf in CONFIG:
        D=table(root,conf)
        n=len(D)
        draws=np.random.default_rng(335).integers(0,n,(20000,n))
        for k,lay in enumerate(('EE','random')):
            for j,domain in enumerate(('near','xor','nonmono')):
                X=D[:,k,j]
                for i,name in enumerate(GROUPS):
                    key=[conf,lay,domain,name]
                    summary.append(key+list(X[:,i].mean(0)))
                    seeds.extend([key+[s]+list(X[s,i]) for s in range(n)])
                for t,c in PAIRS:
                    d=X[:,GROUPS.index(t)]-X[:,GROUPS.index(c)]
                    lo,hi=np.percentile(d[draws].mean(1),[2.5,97.5],axis=0)
                    for m,score_name in enumerate(SCORES):
                        diffs.append([conf,lay,domain,t,c,score_name,d[:,m].mean(),lo[m],hi[m],
                            int((d[:,m]>1e-10).sum()),int((d[:,m]<-1e-10).sum()),n,
                            int((d[:,:2].min(1)>1e-10).sum())])
    write(root/'by_seed.csv','config layout test arm seed '+' '.join(SCORES),seeds)
    write(root/'mean.csv','config layout test arm '+' '.join(SCORES),summary)
    write(root/'diff.csv','config layout test arm control score delta lo hi wins losses n both_gain_seeds',diffs)
    for r in summary:
        if r[0:2]==['main','EE']:
            print(f'{r[2]:10} {r[3]:8}',*(f'{v:6.2f}' for v in r[4:9]))
if __name__=='__main__':report(Path(sys.argv[1] if len(sys.argv)>1 else 'results'))
