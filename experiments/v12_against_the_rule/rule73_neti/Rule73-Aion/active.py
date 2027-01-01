"""Closed archive identification. Queries use past and present only."""
import numpy as np, sys, csv
def create(w,second=False):
    rng=np.random.default_rng(7302 if second else 7301)
    key=w[:,0].astype('<u4')
    ids=np.arange(1000,2000000)
    ids=ids[np.argsort(key[ids],kind='stable')]
    keys=key[ids]
    used=set(np.load('archive.npz')['key'][:,0]) if second else set();rows=[]
    for t in rng.permutation(np.arange(2100000,5499000)):
        k=key[t]
        if k in used:continue
        i,j=np.searchsorted(keys,k,'left'),np.searchsorted(keys,k,'right')
        if j-i<32:continue
        used.add(k)
        rows.append([t,*rng.choice(ids[i:j],32,replace=False)])
        if len(rows)==2000:break
    idx=np.array(rows);assert idx.shape==(2000,33)
    now=np.ascontiguousarray(w[idx,:2]).view('u1').reshape(idx.shape+(16,))[:,:,4:12]
    past=np.stack([(key[idx-d]>>24).astype('u1') for d in range(1,9)],axis=2)
    future=np.packbits(np.stack([w[idx+d,0]&1 for d in range(135)],axis=2).astype('u1'),axis=2,bitorder='little')
    np.savez_compressed('test.npz' if second else 'archive.npz',idx=idx,key=key[idx],features=np.concatenate([now,past],axis=2),future=future)
def study():
    d=np.load('archive.npz')
    assert np.all(d['key']==d['key'][:,0:1]) and len(set(d['key'][:,0]))==2000
    a=np.unpackbits(d['features'],axis=-1,bitorder='little').astype('i2')
    y=d['future']
    n=len(a);i=np.arange(n)
    same=np.all(y==y[:,0:1],axis=-1);same[:,0]=False
    print('Initial equivalent donors (135 outputs)',same.sum())
    log=[]
    for policy in ['nearest','static','adaptive','adaptive+past','adaptive-past-only']:
        left,right=(64,128) if policy=='adaptive-past-only' else (0,128 if policy=='adaptive+past' else 64)
        x=a[:,:,left:right]
        live=np.ones(x.shape[:2],bool)
        chosen=np.zeros((n,x.shape[-1]),bool)
        for t in range(1,9):
            if policy=='nearest':p=np.full(n,t-1)
            else:
                use=np.ones_like(live) if policy=='static' else live
                c=(use[:,None,:].astype('i2')@x).squeeze(1)
                score=np.minimum(c,use.sum(1)[:,None]-c)
                score[chosen]=-1
                p=np.argmax(score,axis=1)
            chosen[i,p]=True
            bit=x[i,:,p]
            live &=(bit==bit[:,:1])
            assert live[:,0].all()
            leftn=live.sum(1)-1
            log.append([policy,t,int((leftn==0).sum()),int(leftn.sum()),int((live&~same).sum()-n),int((same&~live).sum()),int((p+left>=64).sum())])
            if t in [4,6,8]:print(log[-1])
    with open('active.csv','w')as f:csv.writer(f).writerows([['strategy','reads','unique_targets','donors_left','wrong_output_donors_left','equal_output_donors_dropped','past_at_step']]+log)
if __name__=='__main__':
    if 'generate' in sys.argv:
        for b in [False,True]: create(np.memmap('wall512.bin','<u8','r').reshape(-1,8),b)
    study()
