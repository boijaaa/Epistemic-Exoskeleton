"""Exploratory follow-up. A demonstration is a sequence of experiments, not a label.
At test time choose experiments separately, or receive the same 16 examples as before.
"""
from run import *
from analyze import GROUPS,groups,score,write,SCORES
N=8

def teach_order(net,reveal,first,local):
    """Choose before reveal. Only current state, the repeat mask and the last question
    index are needed by H. No answer or example from another problem is accessible.
    """
    b=len(first)
    idx=np.arange(b)
    h=np.zeros((b,net.n))
    hist=np.zeros((b,32)) if net.history else None
    seen=np.zeros((b,32),bool)
    qs=[]; obs=[]; q=first
    for t in range(16):
        if t:
            choices=~seen
            if local:
                # Four input flips, or change from normal to intervention at fixed input.
                dist_one=((np.arange(32)[None,:]^q[:,None])[:,:,None]==np.array([1,2,4,8,16])).any(-1)
                valid=dist_one & choices
                choices=np.where(valid.any(1)[:,None],valid,choices)
            q=np.where(choices,np.abs(logits),np.inf).argmin(1)
        assert not seen[idx,q].any()
        seen[idx,q]=True
        ans=reveal(q)
        qs.append(q);obs.append(ans)
        h=.65*h+.35*np.tanh(net.w[q+32*(ans>0)]+h@net.w[64:])
        if hist is not None: hist[idx,q]=ans
        logits=(h if hist is None else np.hstack([h,hist]))@net.v
    return np.stack(qs),np.stack(obs),seen,logits

def practice(net,qs,obs,y):
    """Teacher and student take the same 16 probes. Truth-only loss."""
    b=len(y); idx=np.arange(b)
    z=np.zeros((17,b,len(net.v)))
    f=np.empty((16,b,net.n))
    mask=np.ones((17,b,32))
    keys=qs+32*(obs>0)
    for t,q in enumerate(qs):
        h=z[t,:,:net.n]
        f[t]=np.tanh(net.w[keys[t]]+h@net.w[64:])
        z[t+1,:,:net.n]=.65*h+.35*f[t]
        mask[t+1:,:, :][:,idx,q]=0
        if net.history:
            z[t+1,:,net.n:]=z[t,:,net.n:]
            z[t+1,idx,net.n+q]=obs[t]
    assert (mask[-1].sum(1)==16).all()
    logits=z@net.v
    net.update((z,f,keys),(np.tanh(logits)-y)*mask)
    return logits[-1]

def ask(net,table,start,local):
    # The only interface to the table during an episode reads the chosen bit.
    idx=np.arange(len(table))
    return teach_order(net,lambda q:table[idx,q],start,local)

def follow(job):
    dest,seed,fold,*strict=job
    near,far,folds=data()
    if strict and strict[0]:
        from strict import by_function
        folds=by_function(near)
    ids=np.where(folds==fold)[0]
    train=near[folds!=fold]
    orders,indices,_=schedule(seed,fold,train)
    train=train*2.-1
    initial=[Observer(12,False,[71,seed,fold]),Observer(64,True,[83,seed,fold])]
    for i in range(WARM):step(initial,orders[i],train[indices[i]],'-',.4)
    test=np.vstack([near[ids],far])*2.-1
    rng=np.random.default_rng([377,seed,fold])
    first=rng.integers(32,size=(LESSONS,BATCH))
    start=rng.integers(32,size=len(test))
    common=[]; independent=[]; paths=[]
    for arm in ARMS:
        pair=copy.deepcopy(initial)
        if arm!='pre':
            for i in range(LESSONS):
                y=train[indices[WARM+i]]
                who=role(arm,i)
                if who=='-':
                    demos=[ask(net,y,first[i],j==0)[:2] for j,net in enumerate(pair)]
                else:
                    demo=ask(pair[int(who=='A')],y,first[i],who=='H')[:2]
                    demos=[demo,demo]
                for net,(qs,obs) in zip(pair,demos):practice(net,qs,obs,y)
        common.append([evaluate(net,orders[-1],make_inputs(test,orders[-1])) for net in pair])
        predicted=[]; queried=[]
        for j,net in enumerate(pair):
            q,obs,seen,logits=ask(net,test,start,j==0)
            queried.append(q.T)
            predicted.append((logits>=0).astype('u1'))
        paths.append(queried)
        independent.append(predicted)
    tag=f'ask_{seed:02d}_{fold}'
    np.savez_compressed(Path(dest)/(tag+'.npz'),fixed=np.packbits(common,axis=-1),
                        active=np.packbits(independent,axis=-1),paths=np.array(paths,dtype='u1'),
                        q=orders[-1],ids=ids)
    return tag

def summarize(dest,mainroot):
    near,far,folds=data()
    hard=check(near,far)
    S=[]
    for s in range(N):
        per=[]
        for f in range(4):
            with np.load(dest/f'ask_{s:02d}_{f}.npz') as saved,np.load(mainroot/f'main_{s:02d}_{f}.npz') as ref:
                assert np.array_equal(saved['q'],ref['q'][0])
                assert np.array_equal(saved['ids'],ref['ids'])
                assert np.array_equal(saved['fixed'][0],ref['pred'][0,0])
                test=np.vstack([near[saved['ids']],far])
                fixed=np.unpackbits(saved['fixed'],axis=-1)
                raw=score(fixed,test[:,hidden_cols(saved['q'])])
                active=np.unpackbits(saved['active'],axis=-1)
                paths=saved['paths']
                assert (np.diff(np.sort(paths,axis=-1).astype(int),axis=-1)>0).all()
                assert (paths[:,:,:,0]==paths[0,0,:,0]).all()
                # Each observer must complete its own unobserved 16 entries.
                np.put_along_axis(active,paths,np.take_along_axis(test[None,None,:],paths,axis=-1),axis=-1)
                own=score(active,test)
                own[:,:,[3,4]]=2*own[:,:,[3,4]]-1
                per.append([[groups(x.mean(1)*100) for x in (r[:,:66],r[:,66:],r[:,66:][:,hard])] for r in [raw,own]])
        S.append(np.mean(per,axis=0))
    S=np.array(S)
    rows=[]; sums=[]; diffs=[]
    draws=np.random.default_rng(335).integers(N,size=(20000,N))
    for k,lay in enumerate(['EE','active']):
        for j,name in enumerate(['near','xor','nonmono']):
            x=S[:,k,j]
            for a,g in enumerate(GROUPS):
                key=[lay,name,g]
                sums.append(key+list(x[:,a].mean(0)))
                for s in range(N):rows.append(key+[s]+list(x[s,a]))
            for ctrl in ['pre','solo','fixedH','fixedA','fixed','block']:
                d=x[:,GROUPS.index('alt')]-x[:,GROUPS.index(ctrl)]
                low,high=np.percentile(d[draws].mean(1),[2.5,97.5],axis=0)
                for m,sc in enumerate(SCORES):
                    diffs.append([lay,name,'alt',ctrl,sc,d[:,m].mean(),low[m],high[m],(d[:,:2].min(1)>1e-10).sum()])
    write(dest/'by_seed.csv','layout test arm seed '+' '.join(SCORES),rows)
    write(dest/'mean.csv','layout test arm '+' '.join(SCORES),sums)
    write(dest/'diff.csv','layout test arm control score delta lo hi both_gain_seeds',diffs)
    for r in sums:
        if r[1]=='near':print(r[:3],np.round(r[3:8],3))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',default='probes')
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--strict',action='store_true')
    p.add_argument('--score-only',action='store_true')
    args=p.parse_args()
    dest=Path(args.out if not args.strict else ("strict_probes" if args.out=="probes" else args.out))
    dest.mkdir(exist_ok=True,parents=True)
    if not args.score_only:
        t=time.monotonic()
        with mp.Pool(args.workers) as pool:
            for tag in pool.imap_unordered(follow,[(dest,s,f,args.strict) for s in range(N) for f in range(4)]):
                print(tag,round(time.monotonic()-t,2),flush=True)
    summarize(dest,Path('strict_results' if args.strict else 'results'))
