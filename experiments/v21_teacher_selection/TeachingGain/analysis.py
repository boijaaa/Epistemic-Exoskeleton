"""Re-score the independent trials, paired across all methods."""
from gain import *
import csv
OUT=Path('results')
METRICS=['H','A','joint','Hbit','Abit']
NAMES=ARMS+['alt']
def save(name,header,rows):
    with open(OUT/name,'w',encoding='utf8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(header.split());w.writerows(rows)
def paired(d):
    ind=np.random.default_rng(8994).integers(0,len(d),(20000,len(d)))
    lo,hi=np.percentile(d[ind].mean(axis=1),[2.5,97.5],axis=0)
    return d.mean(axis=0),lo,hi
def rate(z,truth):
    # train arm, repeat, mode, observer, task, bit
    paths=z['paths']
    assert paths.shape==(len(ARMS),REPS,2,2,len(truth),16)
    assert np.all(np.diff(np.sort(paths.astype(int),axis=-1),axis=-1)>0)
    assert np.all(paths[:,:,0]==z['q'])
    assert np.all(paths[:,:,1,:,:,0]==z['first'][None,:,None,:])
    wrong=np.unpackbits(z['pred'],axis=-1)!=truth
    np.put_along_axis(wrong,paths,False,axis=-1)
    h,a=wrong.sum(-1).transpose(3,0,1,2,4)
    return np.stack([h==0,a==0,(h+a)==0,1-h/16,1-a/16],-1)
def decisions(z,arm,seed,f):
    # (time, H-teaches-A / A-teaches-H)
    teach=z[arm][:,0]
    assert np.all(z[arm]==teach[:,None])
    val=z[arm+'_val'];audit=z[arm+'_audit']
    def effect(v):return ((v[:,:,1,:]==0).sum(-1)-(v[:,:,0,:]==0).sum(-1))[:,::-1]
    v=effect(val);d=effect(audit)
    e=np.zeros(2); saved_est=z['estimate']
    own=z[arm+'_own'][:,:,0];ownmiss=z[arm+'_own'][:,:,1]
    rows=[]
    for i,r in enumerate(teach):
        if arm=='gain':
            np.testing.assert_allclose(e,saved_est[i],rtol=1e-12,atol=1e-12)
        pred=e if arm=='gain' else v[i]
        assert r==winner(pred)
        for j in range(2):
            who='HA'[j]
            student=1-j
            selected=int(r==j+1)
            rows.append([seed,f,arm,i+1,who,selected,own[i,j],own[i,student],ownmiss[i,j],ownmiss[i,student],
                         pred[j],v[i,j],d[i,j],int((audit[i,student,0]==0).sum()),int((audit[i,student,1]==0).sum()),
                         int(audit[i,student,0].sum())-int(audit[i,student,1].sum())])
        e=.9*e+.1*v[i]
    return rows
def collect():
    OUT.mkdir(exist_ok=True)
    near,far,_=data();hard=check(near,far)
    records=[];counter=[];roles=[];changes=[]
    for seed in range(N):
        folds=[]
        for f in range(4):
            with np.load(f'raw/s{seed:02d}_f{f}.npz') as z:
                ids=partition(near,seed,f)
                for key,ix in zip(('train_ids','val_ids','audit_ids','ids'),ids):
                    assert np.array_equal(ix,z[key])
                for a in ['gain','trial']:counter.extend(decisions(z,a,seed,f))
                for a in ARMS[1:]:
                    x=z[a]
                    roles.append([seed,f,a,x.size,int((x==1).sum()),int((x==2).sum()),int((x==0).sum()),
                        int((x[1:]*x[:-1]==2).sum()),int((x[1:]!=x[:-1]).sum())])
                assert (np.sort(z['gain'][:,0].reshape(-1,20))==np.sort(z['permute'][:,0].reshape(-1,20))).all()
                truth=np.vstack([near[ids[-1]],far])
                scores=rate(z,truth)
                cuts=[scores[:,:,:,:66],scores[:,:,:,66:],scores[:,:,:,66:][:,:,:,hard]]
                folds.append(np.stack([cut.mean((1,3))*100 for cut in cuts]))
                # Opposite movements for the same test starting point.
                active=scores[:,:,1,:66,:3].astype(bool)
                a=active[ARMS.index('gain')]
                for k,other in enumerate(ARMS):
                    b=active[k]
                    changes.append([seed,f,other,*list((a&~b).sum((0,1))),*list((~a&b).sum((0,1)))])
        avg=np.mean(folds,axis=0)
        records.append(np.concatenate([avg,avg[:,4:6].mean(1,keepdims=True)],axis=1))
    save('impact.csv','seed fold method update teacher selected own_full peer_full own_errors peer_errors estimated_delta validation_delta audit_delta audit_solo audit_taught audit_bit_delta',counter)
    save('roles.csv','seed fold method exposures H A solo direct_switch role_change',roles)
    save('test_changes.csv','seed fold comparison new_H new_A new_joint lost_H lost_A lost_joint',changes)
    return np.stack(records)
def summarize():
    X=collect()
    rows=[];averages=[];comparisons=[]
    for m,mode in enumerate(['same','active']):
        for t,task in enumerate(['ordinary','xor','nonmono']):
            S=X[:,t,: ,m,:]
            for j,a in enumerate(NAMES):
                rows.extend([mode,task,a,s,*v] for s,v in enumerate(S[:,j]))
                averages.append([mode,task,a,*S[:,j].mean(0)])
            for arm in ('gain','trial'):
                for i,ref in enumerate(NAMES):
                    if arm==ref:continue
                    d=S[:,ARMS.index(arm)]-S[:,i]
                    mu,lo,hi=paired(d)
                    for k,key in enumerate(METRICS):
                        comparisons.append([mode,task,arm,ref,key,mu[k],lo[k],hi[k],(d[:,k]>1e-9).sum(),
                                            (d[:,k]<-1e-9).sum(),(d[:,:2].min(1)>1e-9).sum()])
    save('seeds.csv','mode task method seed '+' '.join(METRICS),rows)
    save('means.csv','mode task method '+' '.join(METRICS),averages)
    save('differences.csv','mode task method comparison metric diff low high up down both_up',comparisons)
    for r in averages:
        if r[1]=='ordinary':print(*r[:3],np.round(r[3:],3))
def breakdown():
    with open(OUT/'impact.csv',encoding='utf8') as f:rows=list(csv.DictReader(f))
    results=[]
    for arm in ('gain','trial'):
        for t in ('H','A'):
            base=[r for r in rows if r['method']==arm and r['teacher']==t]
            for group in ('all','lower','equal','higher','lower_bits'):
                sign={'lower':-1,'equal':0,'higher':1}
                if group=='all':sel=base
                elif group=='lower_bits':sel=[r for r in base if int(r['own_errors'])>int(r['peer_errors'])]
                else:sel=[r for r in base if np.sign(int(r['own_full'])-int(r['peer_full']))==sign[group]]
                for chosen in ('1','0'):
                    q=[r for r in sel if r['selected']==chosen]
                    if not q:continue
                    v=np.array([[int(r[j]) for j in ['validation_delta','audit_delta','audit_bit_delta','seed']] for r in q])
                    d=v[:,1]
                    output=[arm,t,group,chosen,len(sel),len(q),int((v[:,0]>0).sum()),int((d>0).sum()),int((d==0).sum()),int((d<0).sum()),
                        int(d.sum()),d.mean()*100/33,v[:,2].mean()*100/(33*16),int(((v[:,0]>0)&(d>0)).sum())]
                    n=np.bincount(v[:,3],minlength=N);s=np.bincount(v[:,3],weights=d,minlength=N)
                    index=np.random.default_rng(93).integers(0,N,(20000,N))
                    sizes=n[index].sum(1); sums=s[index].sum(1)
                    results.append(output+list(np.percentile(100*sums[sizes>0]/(33*sizes[sizes>0]),[2.5,97.5])))
    save('impact_summary.csv','method teacher group chosen eligible count val_up audit_up audit_tie audit_down net_items mean_gain_pp mean_bit_gain_pp val_and_audit_up low high',results)
    for row in results:
        if row[2] in ('all','lower') and row[3]=='1':print(row[:11], np.round(row[11:],4))
if __name__=='__main__':
    summarize()
    breakdown()
