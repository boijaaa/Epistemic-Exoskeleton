"""Independent audit of saved predictions and offline branch counts."""
from gain import *
from diagnostics import table
def verify():
    near,far,_=data()
    hard=check(near,far)
    seed_scores={(r['method'],int(r['seed']),r['mode'],r['task']):[float(r[c]) for c in ('H','A','joint','Hbit','Abit')] for r in table('seeds.csv')}
    impact_log={(r['method'],int(r['seed']),int(r['fold']),r['teacher'],int(r['update'])):r for r in table('impact.csv')}
    total=0
    for s in range(N):
        parts=[]
        for f in range(4):
            with np.load(f'raw/s{s:02d}_f{f}.npz') as z:
                split=[z[k] for k in ('train_ids','val_ids','audit_ids','ids')]
                assert np.array_equal(np.sort(np.concatenate(split)),np.arange(len(near)))
                assert list(map(len,split))==[132,33,33,66]
                for j,x in enumerate(split):
                    for y in split[:j]:
                        assert not set(map(tuple,near[x,:16])) & set(map(tuple,near[y,:16]))
                test=np.vstack([near[split[-1]],far])
                paths=z['paths']
                submitted=np.unpackbits(z['pred'],axis=-1)
                # Complete the 32-answer tables using the revealed bits.
                np.put_along_axis(submitted,paths,np.take_along_axis(test[None,None,None,None,:],paths,axis=-1),axis=-1)
                miss=np.count_nonzero(submitted!=test,axis=-1)
                correct=(miss==0)
                arr=np.stack([correct[:,:,:,0],correct[:,:,:,1],correct.all(3),
                              1-miss[:,:,:,0]/16,1-miss[:,:,:,1]/16],axis=-1)
                assert np.all(arr[:,0:1,0]==arr[:,:,0])
                parts.append([a.mean((1,3)) for a in (arr[...,:66,:],arr[...,66:,:],arr[...,66:,:][...,hard,:])])
                for arm in ['gain','trial']:
                    roles=z[arm][:,0]
                    for j,learner in enumerate([1,0]):
                        changes=[]
                        for key in ['val','audit']:
                            errors=z[arm+'_'+key][:,learner]
                            changes.append(np.sum(errors[:,1]==0,1)-np.sum(errors[:,0]==0,1))
                        for t in range(LESSONS):
                            r=impact_log[arm,s,f,'HA'[j],t+1]
                            assert int(r['selected'])==(roles[t]==j+1)
                            assert int(r['validation_delta'])==changes[0][t] and int(r['audit_delta'])==changes[1][t]
        avg=100*np.mean(parts,0)
        for j,task in enumerate(['ordinary','xor','nonmono']):
            for k,mode in enumerate(['same','active']):
                pred=avg[j,:,k]
                for name,values in zip(ARMS+['alt'],list(pred)+[pred[4:6].mean(0)]):
                    assert np.allclose(values,seed_scores[name,s,mode,task],rtol=0,atol=1e-10)
                    total+=1
    print('Reconciled',total,'seed-level scores and',len(impact_log),'potential effects and decisions. Disjoint function groups confirmed.')
if __name__=='__main__':verify()
