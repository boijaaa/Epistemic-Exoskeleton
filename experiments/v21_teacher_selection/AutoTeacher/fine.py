"""Exploratory test. Re-evaluate each unknown answer after each new observation."""
from experiment import *
LARMS=['local','localShuffle']
class BitForecaster:
    def __init__(self):
        self.total=np.full(320,2.)
        self.bad=[np.ones(320),np.ones(320)]
    def vote(self,pred):
        code=10*np.arange(32,dtype=np.int32)+np.clip(((pred+1)*5).astype(np.int32),0,9)
        h,a=[v/self.total for v in self.bad]
        roles=(h<a).astype('u1')+2*(a<h).astype('u1')
        return roles[code],code
    def feedback(self,code,bad):
        self.total+=np.bincount(code,minlength=320)
        for j in range(2):
            self.bad[j]+=np.bincount(code,weights=bad[j],minlength=320)

def decide(forecasts,ps):
    choices=[]; keys=[]
    for c,p in zip(forecasts,ps):
        votes,codes=c.vote(p)
        choices.append(votes)
        keys.append(codes)
    return np.where(choices[0]==choices[1],choices[0],np.uint8(0)),choices,keys

def diag(roles,mask,wrongs):
    r=roles*mask
    h=r==1; a=r==2
    prev=r[:-1]; now=r[1:]
    badh,bada=wrongs
    right=(h & ~badh & bada)|(a & ~bada & badh)
    wrong=(h & badh & ~bada)|(a & bada & ~badh)
    return [h.sum(),a.sum(),mask.sum()*BATCH-h.sum()-a.sum(),
            ((prev==1)&(now==2)).sum(),((prev==2)&(now==1)).sum(),
            mask[1:].sum()*BATCH,(right|wrong).sum(),right.sum(),wrong.sum(),
            h[:,:,:16].sum(),h[:,:,16:].sum(),a[:,:,:16].sum(),a[:,:,16:].sum(),(right&h).sum(),(wrong&h).sum(),
            (right&a).sum(),(wrong&a).sum()]

def move(pair,order,visible):
    p,c=zip(*[net.observe(order,visible) for net in pair])
    return [v[1:] for v in p],c

def fit(pair,caches,ps,roles,y,mask):
    for j,(net,cache,p) in enumerate(zip(pair,caches,ps)):
        target=np.where(roles==2-j,.6*y+.4*ps[1-j],y)
        d=np.empty((17,len(y),32))
        d[0]=-y
        d[1:]=(p-target)*mask
        net.update(cache,d)

def fine_job(job):
    dest,split,seed,fold=job
    near,far,folds=data()
    if split=='strict':folds=by_function(near)
    train=near[folds!=fold]
    orders,indices,_=schedule(seed,fold,train)
    train=train*2.-1
    initial=[Observer(12,False,[71,seed,fold]),Observer(64,True,[83,seed,fold])]
    for i in range(WARM):step(initial,orders[i],train[indices[i]],'-',.4)
    pairs=[initial,copy.deepcopy(initial)]
    forecast=[BitForecaster(),BitForecaster()]
    rng=np.random.default_rng([549,seed,fold])
    trace=[]; conflicts=[];examples={}
    for i in range(WARM,WARM+LESSONS):
        order=orders[i]
        y=train[indices[i]]
        visible=y[:,order]
        mask=np.ones((16,1,32),bool)
        for t,q in enumerate(order):mask[t:,0,q]=False
        ps,caches=move(initial,order,visible)
        roles,votes,keys=decide(forecast,ps)
        shuffled=roles[:,rng.permutation(BATCH),:]
        wrongs=[(p>=0)!=(y>0) for p in ps]
        idx=np.broadcast_to(mask,roles.shape)
        errors=[w[idx] for w in wrongs]
        for k,cal in enumerate(forecast):cal.feedback(keys[k][idx],errors)
        conflicts.append(np.count_nonzero((votes[0]!=votes[1])&mask))
        ps2,cache2=move(pairs[1],order,visible)
        wrongs2=[(p>=0)!=(y>0) for p in ps2]
        trace.append([diag(roles,mask,wrongs),diag(shuffled,mask,wrongs2)])
        fit(initial,caches,ps,roles,y,mask)
        fit(pairs[1],cache2,ps2,shuffled,y,mask)
        if seed==fold==0 and i in [WARM,WARM+1,WARM+119,WARM+239]:
            examples['roles_'+str(i-WARM)]=np.where(mask,roles,3).astype('u1')
    ids=np.where(folds==fold)[0]
    test=np.vstack([near[ids],far])
    tagged=[exam(pair,test,orders[-1],None) for pair in pairs]
    pred=np.array([x[0][0] for x in tagged])
    fn=f'{split}_fine_{seed:02d}_{fold}.npz'
    np.savez_compressed(Path(dest)/fn,ids=ids,q=orders[-1],pred=np.packbits(pred,axis=-1),
                        trace=np.array(trace,dtype='i4'),conflicts=np.array(conflicts,dtype='i4'),**examples)
    return fn
def fine_jobs(out):
    return [(str(out),'strict',s,f) for s in range(8) for f in range(4)]
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',default='fine_raw')
    p.add_argument('--workers',type=int,default=4)
    args=p.parse_args()
    Path(args.out).mkdir(exist_ok=True,parents=True)
    t=time.monotonic()
    with mp.Pool(args.workers) as pool:
        for i,name in enumerate(pool.imap_unordered(fine_job,fine_jobs(args.out))):
            print(i+1,name,round(time.monotonic()-t,2),flush=True)
