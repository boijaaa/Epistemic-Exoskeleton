"""Train two observers with an independent forecast of both performances on each side."""
import sys, os
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'prev'))
from run import (data,check,Observer,step,role,schedule,evaluate,make_inputs,hidden_cols,
                 WARM,LESSONS,BATCH,copy,np,mp,time,argparse)
from strict import by_function
from questions import ask,practice
ARMS=['pre','solo','fixedH','fixedA','altH','altA','auto','shuffle','global']
N={'predict':16,'probe':8}
# All proposals use an absolute coding: 0=self-study, 1=H teacher, 2=A teacher.
class Forecaster:
    """Shrunk frequency estimates for self and partner; no clock or expert label.
    Scores are fractions of final 16 bits missed per training problem before updating.
    Context uses the first observed entry's identity/value and ONLY this network's confidence.
    """
    def __init__(self):
        self.count=[np.zeros(n) for n in (1,2,64,64*10)]
        self.total=[np.zeros((n,2)) for n in (1,2,64,64*10)]
    def forecast(self,net,first,value,global_only=False):
        key=first+32*(value>0)
        h=.35*np.tanh(net.w[key])
        if net.history:
            v=np.zeros((len(first),32))
            v[np.arange(len(v)),first]=value
            h=np.hstack([h,v])
        strength=np.abs(np.tanh(h@net.v))
        strength[np.arange(len(first)),first]=0.
        b=np.minimum(9,(strength.sum(1)*10/31).astype(int))
        fields=[np.zeros_like(first),first//16,key,key*10+b]
        if global_only:fields=fields[:1]
        prior=np.full((len(first),2),.5)
        for i,k in enumerate(fields):
            prior=(self.total[i][k]+8*prior)/(self.count[i][k,None]+8)
        return prior,fields
    def feedback(self,fields,errors):
        for n,s,k in zip(self.count,self.total,fields):
            n+=np.bincount(k,minlength=len(n))
            for i in range(2):s[:,i]+=np.bincount(k,weights=errors[:,i],minlength=len(n))

def choose(pair,estimators,first,value,global_only=False):
    pre=[cal.forecast(net,first,value,global_only) for cal,net in zip(estimators,pair)]
    estimates=np.stack([p[0] for p in pre],axis=1)
    vote=np.where(estimates[:,:,0]<estimates[:,:,1],1,np.where(estimates[:,:,1]<estimates[:,:,0],2,0))
    send=np.where(vote[:,0]==vote[:,1],vote[:,0],0)
    return send,vote,estimates,[p[1] for p in pre]

def prediction(pair,order,y,who):
    # The decision follows the first reveal. At prefix 0 both nets have zero
    # features, so the teacher has no effect. We mask advice at that prefix.
    (h,ch),(a,ca)=[m.observe(order,y[:,order]) for m in pair]
    missing=np.ones((17,1,32))
    for j,q in enumerate(order):missing[j+1:,0,q]=0
    errs=np.stack([((p[-1]>=0)!=(y>0))*missing[-1] for p in (h,a)]).sum(-1).T/16.
    for j,(p,peer,cache) in enumerate([(h,a,ch),(a,h,ca)]):
        target=np.where((who==2-j)[None,:,None],.6*y+.4*peer,y)
        target[0]=y
        pair[j].update(cache,(p-target)*missing)
    return errs

def observation(pair,first,y,who):
    # Generate both trajectories before updating; select only the designated
    # teacher's path, and on abstention keep each observer's own path.
    tours=[ask(m,y,first,j==0) for j,m in enumerate(pair)]
    errors=[]
    for j,net in enumerate(pair):
        other=(who==2-j)[None,:]
        qs,obs=[np.where(other,tours[1-j][k],tours[j][k]) for k in range(2)]
        log=practice(net,qs,obs,y)
        errors.append((((log>=0)!=(y>0))*unseen(qs)).sum(1)/16)
    return np.stack(errors,axis=1)

def unseen(qs):
    mask=np.ones((qs.shape[1],32),bool)
    np.put_along_axis(mask,qs.T,False,axis=1)
    return mask

def exam(pair,test,q,start):
    pred=[]; paths=[]
    for j,net in enumerate(pair):
        # A single observer in each test call, no roles or estimation tables.
        y=test*2.-1
        ans=net.predict(q,make_inputs(y,q))>=0
        pred.append(ans)
        paths.append(np.tile(q,(len(test),1)))
        if start is not None:
            qs,_,_,log=ask(net,y,start,j==0)
            pred.append(log>=0)
            paths.append(qs.T)
    return (np.array(pred).reshape(2,-1,len(test),32).swapaxes(0,1),
            np.array(paths,dtype='u1').reshape(2,-1,len(test),16).swapaxes(0,1))

def run_one(job):
    dest,split,mode,seed,fold=job
    near,far,folds=data()
    check(near,far)
    if split=='strict':folds=by_function(near)
    ids=np.where(folds==fold)[0]
    train=near[folds!=fold]
    orders,indices,_=schedule(seed,fold,train)
    train=train*2.-1
    initial=[Observer(12,False,[71,seed,fold]),Observer(64,True,[83,seed,fold])]
    for i in range(WARM):step(initial,orders[i],train[indices[i]],'-',.4)
    test=np.vstack([near[ids],far])
    rng=np.random.default_rng([377,seed,fold])
    firsts=rng.integers(32,size=(LESSONS,BATCH))
    start=rng.integers(32,size=len(test)) if mode=='probe' else None
    rng=np.random.default_rng([121,seed,fold])
    predictions=[]; paths=[]; logs={}; snapshots={}
    for arm in ARMS:
        pair=copy.deepcopy(initial)
        estimators=[Forecaster(),Forecaster()]
        trace=[];err_log=[];est_log=[];votes=[]
        for i in range(0 if arm=='pre' else LESSONS):
            y=train[indices[WARM+i]]
            q=orders[WARM+i]
            first=firsts[i] if mode=='probe' else np.full(BATCH,q[0])
            if arm in ('auto','global'):
                who,vote,est,fields=choose(pair,estimators,first,y[np.arange(BATCH),first],arm=='global')
                if arm=='auto':
                    est_log.append(est)
                    votes.append(vote)
            elif arm=='shuffle':
                who=rng.permutation(logs['auto'][i])
            else:
                who=np.full(BATCH,'-HA'.index(role(arm,i)))
            errs=prediction(pair,q,y,who) if mode=='predict' else observation(pair,first,y,who)
            if arm in ('auto','global'):
                for cal,keys in zip(estimators,fields):cal.feedback(keys,errs)
            if arm in ('auto','global','shuffle'):
                trace.append(who)
                err_log.append((errs*16).astype('u1'))
        if arm in ('auto','global','shuffle'):
            logs[arm]=np.array(trace,dtype='u1')
            logs[arm+'_wrong']=np.array(err_log,dtype='u1')
        if arm=='auto':
            logs['vote']=np.array(votes,dtype='u1')
            logs['est']=np.array(est_log,dtype='f4')
            assert np.allclose([x.count[0].sum() for x in estimators],BATCH*LESSONS)
            if seed==fold==0:
                for k,net in zip('HA',pair):
                    snapshots[k+'w']=net.w
                    snapshots[k+'v']=net.v
        assert all(net.t==WARM+(arm!='pre')*LESSONS for net in pair)
        pred,path=exam(pair,test,orders[-1],start)
        predictions.append(pred);paths.append(path)
    fn=f'{split}_{mode}_{seed:02d}_{fold}.npz'
    if mode=='predict':firsts=np.repeat(orders[WARM:-1,0,None],BATCH,axis=1)
    np.savez_compressed(Path(dest)/fn,ids=ids,first=firsts.astype('u1'),
        pred=np.packbits(predictions,axis=-1),paths=np.stack(paths),**logs,**snapshots)
    return fn

def jobs(out):
    return [(str(out),split,mode,s,f) for split in ['strict','near'] for mode in ['probe','predict']
            for s in range(N[mode]) for f in range(4)]
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',default='raw')
    p.add_argument('--workers',type=int,default=6)
    p.add_argument('--smoke',action='store_true')
    args=p.parse_args()
    Path(args.out).mkdir(exist_ok=True,parents=True)
    plan=jobs(args.out)
    if args.smoke:plan=[plan[0],plan[32]]
    t=time.monotonic()
    with mp.Pool(args.workers) as pool:
        for i,name in enumerate(pool.imap_unordered(run_one,plan)):
            print(f'{i+1}/{len(plan)} {name} {time.monotonic()-t:.2f}s',flush=True)
