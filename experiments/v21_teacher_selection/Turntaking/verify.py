"""Tests of source identity, independent inference, schedules, paired controls and saved scores."""
from run import *
from analyze import report
import tempfile, hashlib, csv, sys

def integrity():
    for fn,meta in json.loads(Path('upstream/manifest.json').read_text()).items():
        body=(Path('upstream')/fn).read_bytes()
        assert hashlib.sha1(b'blob '+str(len(body)).encode()+b'\0'+body).hexdigest()==meta['blob']
    near,far,folds=data()
    hard=check(near,far)
    print('git sources 4/4. Distinct rows',len(near),len(far),'nonmonotone',hard.sum())
    for a in ARMS[1:]:
        roles=[role(a,i) for i in range(LESSONS)]
        assert roles.count('H')==({'solo':0,'fixedH':240,'fixedA':0}.get(a,120))
        assert roles.count('A')==({'solo':0,'fixedH':0,'fixedA':240}.get(a,120))
        switches=sum(x!=y for x,y in zip(roles,roles[1:]))
        assert switches==(239 if a.startswith('alt') else 1 if a.startswith('block') else 0)
    return near,far,folds

def controls():
    rng=np.random.default_rng(82)
    batch=(rng.integers(2,size=(7,32))*2.-1)
    pair=[Observer(12,False,8),Observer(64,True,11)]
    q=rng.permutation(32)[:16]
    p=copy.deepcopy(pair)
    r=copy.deepcopy(pair)
    step(pair,q,batch,'-',.4)
    step(p,q,batch,'A',.4)
    step(r,q,batch,'H',.4)
    for s in (0,1):
        for key in ('w','v'):
            param=lambda nets:getattr(nets[s],key)
            assert np.array_equal(param(pair),param([r,p][s]))
            assert not np.array_equal(param(pair),param([p,r][s]))
    for net in pair:
        orig=net.predict(q,batch[:,q])
        assert np.allclose(orig,np.vstack([net.predict(q,b[None,q]) for b in batch]))
        modified=batch.copy()
        modified[:,hidden_cols(q)]*=-1
        assert np.array_equal(orig,net.predict(q,make_inputs(modified,q)))
        # Prefix invariance, including peer predictions used for training.
        test=batch[:,q].copy()
        test[:,6:]*=-1
        assert np.array_equal(net.observe(q,test)[0][:7],net.observe(q,batch[:,q])[0][:7])
    print('Role schedule, teacher independence, update effects, hidden-label and prefix tests passed.')

def inference(root,near,far):
    # Re-evaluate both saved networks one at a time using a second AK recurrence implementation.
    with np.load(root/'main_00_0.npz') as f,np.load(root/'example_weights.npz') as weights:
        test=np.vstack((near[f['ids']],far))
        for i,arm in enumerate(ARMS):
            for j,who in enumerate('HA'):
                w,v=[weights[arm+who+k] for k in ('w','v')]
                for k,q in enumerate(f['q']):
                    h=np.zeros((len(test),w.shape[1]))
                    hist=np.zeros(test.shape)
                    for col in q:
                        vec=np.eye(64)[col+32*test[:,col]]
                        h=.65*h+.35*np.tanh(np.hstack((vec,h))@w)
                        if who=='A':hist[:,col]=2.*test[:,col]-1
                    z=h if who=='H' else np.hstack((h,hist))
                    recovered=((z@v)[:,hidden_cols(q)]>=0)
                    assert np.array_equal(recovered,np.unpackbits(f['pred'][i,k,j],axis=-1))
    print('Independent inference 32/32 arrays matched.')
def files(root,folds):
    for c in SEEDS:
        for s in range(SEEDS[c]):
            for fold in range(4):
                with np.load(root/f'{c}_{s:02d}_{fold}.npz') as f:
                    assert np.array_equal(f['ids'],np.where(folds==fold)[0])
                    assert f['batches'].max()<198
                    assert f['pred'].shape==(8,2,2,186,2)
                    assert np.all(np.diff(np.sort(np.vstack((f['train_orders'],f['q']))),axis=-1)>0)
                    assert f['train_orders'].shape==(304,16)
                    assert not (f['train_orders']==f['q'][0]).all(axis=1).any()
                    if c!='main':
                        with np.load(root/f'main_{s:02d}_{fold}.npz') as g:
                            for key in ['batches','train_orders','q','ids']:
                                assert np.array_equal(f[key],g[key])
                            if c=='soft20':assert np.array_equal(f['pred'][:2],g['pred'][:2])
    print('All 128 split, seed and schedule files checked; paired controls matched.')
def replay(root,all_jobs):
    with tempfile.TemporaryDirectory() as d:
        jobs=[(d,c,s,f) for c in CONFIG for s in range(SEEDS[c]) for f in range(4)]
        jobs=jobs if all_jobs else jobs[:1]
        with mp.Pool(4) as pool:
            for tag in pool.imap_unordered(trial,jobs):
                with np.load(Path(d)/(tag+'.npz')) as f,np.load(root/(tag+'.npz')) as g:
                    assert all(np.array_equal(f[k],g[k]) for k in g.files)
        print('Retrained and matched',len(jobs),'runs.')
if __name__=='__main__':
    root=Path('results')
    near,far,folds=integrity()
    controls()
    inference(root,near,far)
    files(root,folds)
    if '--replay' in sys.argv or '--full' in sys.argv: replay(root,'--full' in sys.argv)
