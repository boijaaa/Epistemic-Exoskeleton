"""Recount saved correct and joint answers independently without applying score().
Also test individual query masks and compare the shared-order training code paths.
"""
from run import *
from strict import by_function
from questions import ask,practice
import csv
def verify_probes():
    rng=np.random.default_rng(54)
    tab=rng.integers(2,size=(64,32))*2.-1
    for h,n in [(False,12),(True,64)]:
        a=Observer(n,h,24)
        b=copy.deepcopy(a)
        c=copy.deepcopy(a)
        q=rng.permutation(32)[:16]
        step([a,c],q,tab,'-',.4)
        practice(b,np.tile(q[:,None],(1,len(tab))),tab[:,q].T,tab)
        assert np.array_equal(a.w,b.w) and np.array_equal(a.v,b.v)
        start=rng.integers(32,size=len(tab))
        qs,obs,seen,log=ask(b,tab,start,not h)
        hidden_changed=np.where(seen,tab,-tab)
        q2,o2,s2,l2=ask(b,hidden_changed,start,not h)
        assert np.array_equal(qs,q2) and np.array_equal(log,l2)
        assert np.allclose(np.tanh(log),np.vstack([b.predict(seq,x[None,seq]) for seq,x in zip(qs.T,tab)]))
        assert np.all(seen.sum(axis=1)==16)
        assert np.allclose(obs.T,np.take_along_axis(tab,qs.T,axis=-1))
    print('Adaptive observations: unseen labels can be inverted without changing queries or predictions.')
def audit(name):
    root=Path(name)
    near,far,folds=data()
    hard=check(near,far)
    strict=name.startswith('strict')
    probe='probes' in name
    if strict:folds=by_function(near)
    with open(root/'by_seed.csv') as f:
        ref={(r.get('config','main'),r['layout'],r['test'],r['arm'],int(r['seed'])):
             [float(r[m]) for m in ['H','A','both','Hbit','Abit']] for r in csv.DictReader(f)}
    ntests=0
    for c in (CONFIG if name=='results' else ['main']):
        for s in range(8 if probe else SEEDS[c]):
            accum={}
            for f in range(4):
                tag='ask' if probe else c
                with np.load(root/f'{tag}_{s:02d}_{f}.npz') as z:
                    ids=z['ids']
                    assert np.array_equal(ids,np.where(folds==f)[0])
                    test=np.vstack((near[ids],far))
                    scenarios=['EE','active'] if probe else (['EE'] if strict else ['EE','random'])
                    for k,lay in enumerate(scenarios):
                        if lay=='active':
                            pred=np.unpackbits(z['active'],axis=-1)
                            mask=np.ones_like(pred,bool)
                            np.put_along_axis(mask,z['paths'],False,axis=-1)
                            assert (mask.sum(-1)==16).all()
                            wrong=(mask & (pred!=test)).sum(-1)
                        else:
                            q=z['q'] if probe else z['q'][k]
                            truth=test[:,[i for i in range(32) if i not in q]]
                            pred=np.unpackbits(z['fixed'] if probe else z['pred'][:,k],axis=-1)
                            wrong=(pred!=truth).sum(-1)
                            if not probe or lay=='EE':
                                for j,arm in enumerate(('fixedH','fixedA')):
                                    assert np.array_equal(pred[ARMS.index(arm),j],pred[ARMS.index('solo'),j])
                        for j,arm in enumerate(ARMS):
                            for test_name,span in [('near',np.arange(66)),('xor',66+np.arange(120)),('nonmono',66+np.flatnonzero(hard))]:
                                if strict and not probe:
                                    if test_name!='near':continue
                                    test_name='strict'
                                h,a=wrong[j][:,span]
                                row=np.array([(h==0).mean(),(a==0).mean(),((h+a)==0).mean(),1-h.mean()/16,1-a.mean()/16])*100
                                accum.setdefault((c,lay,test_name,arm,s),[]).append(row)
            for key,rows in accum.items():
                assert np.allclose(ref[key],np.mean(rows,axis=0),rtol=0,atol=1e-10)
                ntests+=1
    for key,row in ref.items():
        c,l,t,a,s=key
        if a in ['fixed','block','alt']:
            mid=(np.array(ref[c,l,t,a+'A',s])+np.array(ref[c,l,t,a+'H',s]))/2
            assert np.allclose(mid,row,rtol=0,atol=1e-10)
    print(name,ntests,'groups rescored. All matched.')
if __name__=='__main__':
    verify_probes()
    for f in ('results','probes','strict_results','strict_probes'):audit(f)
