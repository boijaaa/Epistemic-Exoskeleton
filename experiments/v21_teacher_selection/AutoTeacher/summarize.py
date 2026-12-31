"""Score stored predictions and separate the occurrence of swaps from their value."""
from experiment import *
from fine import LARMS
import csv,collections
OUT=Path('scores')
METRICS=['H','A','both','Hbit','Abit']
def write(path,fields,rows):
    with open(path,'w',encoding='utf8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(fields.split())
        w.writerows(rows)
def score(pred,paths,truth):
    assert np.all(np.diff(np.sort(paths.astype(int),axis=-1),axis=-1)>0)
    err=pred!=truth[None,None,:,:]
    np.put_along_axis(err,paths,False,axis=-1)
    h,a=err.sum(-1).transpose(1,0,2)
    return np.stack([h==0,a==0,(h+a)==0,1-h/16,1-a/16],axis=-1)
def select(a):
    return list(a)+[a[4:6].mean(0),a[2:4].mean(0)]
def summarize(folder=Path('raw'),fine_root=Path('fine_raw'),strict_only=False):
    OUT.mkdir(exist_ok=True)
    near,far,standard=data()
    hard=check(near,far)
    all_scores=collections.defaultdict(list)
    routes=[]; history=[]; detail=[]; local=[]; events=[]
    for split in (['strict'] if strict_only else ['strict','near']):
        folds=by_function(near) if split=='strict' else standard
        for mode in ['probe','predict']:
            for seed in range(N[mode]):
                for fold in range(4):
                    label=[split,mode,seed,fold]
                    with np.load(folder/f'{split}_{mode}_{seed:02d}_{fold}.npz') as z:
                        ids=z['ids']
                        assert np.array_equal(ids,np.flatnonzero(folds==fold))
                        truth=np.vstack([near[ids],far])
                        pred=np.unpackbits(z['pred'],axis=-1)
                        paths=z['paths']
                        vote=z['vote']
                        assert np.array_equal(z['auto'],np.where(vote[:,:,0]==vote[:,:,1],vote[:,:,0],0))
                        assert (np.sort(z['auto'],axis=1)==np.sort(z['shuffle'],axis=1)).all()
                        conflict=(vote[:,:,0]!=vote[:,:,1]).sum()
                        est=z['est']
                        for cond in ['auto','shuffle','global']:
                            r=z[cond].astype(int)
                            w=z[cond+'_wrong'].astype(int)
                            wronggap=np.where(r==1,w[:,:,1]-w[:,:,0],w[:,:,0]-w[:,:,1])
                            gap=wronggap[r>0]
                            transitions=r[:-1]*r[1:]==2
                            ha=((r[:-1]==1)&(r[1:]==2)).sum()
                            ah=transitions.sum()-ha
                            assert ha+ah==transitions.sum()
                            cal=abs(est-w[:,:,None,:]/16.).mean((0,1)).ravel() if cond=='auto' else ['']*4
                            routes.append(label+[cond,r.size,(r==1).sum(),(r==2).sum(),(r==0).sum(),ha,ah,transitions.size,
                                             int((gap>0).sum()),int((gap<0).sum()),int((gap==0).sum()),
                                             int(gap.sum()),conflict if cond=='auto' else '',*cal])
                            if cond=='auto':
                                for t in range(LESSONS):
                                    history.append(label+[t,int((r[t]==1).sum()),int((r[t]==2).sum()),
                                      int((r[t]==0).sum()),int(transitions[t-1].sum()) if t else 0])
                                for family in (0,1):
                                    for k in (1,2):
                                        pick=(r==k)&(z['first']//16==family)
                                        e=wronggap[pick]
                                        detail.append(label+[family,k,len(e),(e>0).sum(),(e<0).sum(),(e==0).sum(),e.sum()])
                    def add(method,raw,arms):
                        for domain,cut in [('circuit',raw[:,:66]),('xor',raw[:,66:]),('hard',raw[:,66:][:,hard])]:
                            key=(split,method,domain,seed)
                            all_scores[key].append(np.array(select(cut.mean(1)*100)))
                            if domain=='circuit':
                                key=list(key)+[fold]
                                target=arms.index('local') if method=='fine' else arms.index('auto')
                                x=cut[target,:,:3]==1
                                for k,m in enumerate(arms):
                                    if k==target:continue
                                    y=cut[k,:,:3]==1
                                    events.append(key+[m,*list((x&~y).sum(0)),*list((y&~x).sum(0))])
                    raw=score(pred[:,0],paths[:,0],truth)
                    add('advice' if mode=='predict' else 'common',raw,ARMS)
                    if mode=='probe':add('active',score(pred[:,1],paths[:,1],truth),ARMS)
                    if mode=='predict' and split=='strict' and seed<8:
                        with np.load(fine_root/f'strict_fine_{seed:02d}_{fold}.npz') as f:
                            assert np.array_equal(ids,f['ids']) and np.all(f['q']==paths[:,0])
                            fine_pred=np.unpackbits(f['pred'],axis=-1)
                            fine_score=score(fine_pred,paths[:2,0],truth)
                            add('fine',np.concatenate([raw,fine_score]),ARMS+LARMS)
                            trace=f['trace']
                            assert (trace[:,0,:6]==trace[:,1,:6]).all()
                            assert np.all(trace[:,:,:3].sum(-1)==sum(range(16,32))*64)
                            for j,k in enumerate(LARMS):
                                local.append([seed,fold,k,*list(trace[:,j].sum(0)),int(f['conflicts'].sum()) if j==0 else ''])
    write(OUT/'roles.csv','split mode seed fold arm n H A solo HA AH transitions win lose tie student_extra_wrong conflicts maeHH maeHA maeAH maeAA',routes)
    write(OUT/'role_history.csv','split mode seed fold update H A solo switches',history)
    write(OUT/'by_kind.csv','split mode seed fold first_type teacher n win lose tie student_extra_wrong',detail)
    write(OUT/'local_roles.csv','seed fold arm H A solo HA AH transitions disagree teacher_correct teacher_wrong Hout Hflip Aout Aflip Hcorrect Hwrong Acorrect Awrong conflicts',local)
    write(OUT/'changes.csv','split method domain seed fold comparator gainH gainA gainBoth lostH lostA lostBoth',events)
    records=[]; averages=[]; diffs=[]
    for split,method,domain in sorted({key[:3] for key in all_scores}):
        key=(split,method,domain)
        n=16 if method=='advice' else 8
        names=ARMS+(LARMS if method=='fine' else [])+['alt','fixed']
        allrows=[all_scores[key+(seed,)] for seed in range(n)]
        assert all(len(g)==4 for g in allrows)
        X=np.mean(allrows,axis=1)
        draws=np.random.default_rng(773).integers(n,size=(20000,n))
        idx=names.index('local' if method=='fine' else 'auto')
        for j,name in enumerate(names):
            records.extend(list(key)+[name,s]+list(row) for s,row in enumerate(X[:,j]))
            averages.append(list(key)+[name,n]+list(X[:,j].mean(0)))
            if j==idx:continue
            d=X[:,idx]-X[:,j]
            low,high=np.percentile(d[draws].mean(1),[2.5,97.5],axis=0)
            for c,metric in enumerate(METRICS):
                diffs.append(list(key)+[names[idx],name,metric,n,d[:,c].mean(),low[c],high[c],
                    int((d[:,c]>1e-8).sum()),int((d[:,c]<-1e-8).sum()),int((d[:,:2].min(1)>1e-8).sum())])
        if domain=='circuit':
            print(split,method)
            for j,g in enumerate(names):print(g,X[:,j].mean(0).round(3))
    write(OUT/'by_seed.csv','split method domain arm seed '+' '.join(METRICS),records)
    write(OUT/'mean.csv','split method domain arm seeds '+' '.join(METRICS),averages)
    write(OUT/'contrasts.csv','split method domain arm comparator metric seeds delta low high improved declined both_improved',diffs)
if __name__=='__main__':summarize()
