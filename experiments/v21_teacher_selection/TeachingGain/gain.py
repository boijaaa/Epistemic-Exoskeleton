"""Estimate how the peer's chosen observations change learning relative to self-study."""
from base.experiment import (np,Path,copy,mp,time,argparse,data,check,Observer,step,role,
    schedule,by_function,ask,practice,unseen,exam,Forecaster,choose,BATCH,WARM,LESSONS)
N,REPS=16,4
ARMS=['pre','solo','fixedH','fixedA','altH','altA','old','oldBatch','gain','permute','trial']
# 0=self, 1=H teaches A, 2=A teaches H
def winner(effects):
    h,a=effects
    if max(h,a)<=0 or abs(h-a)<1e-12:return 0
    return 1 if h>a else 2

def partition(near,seed,f):
    folds=by_function(near)
    v=(f+1+seed%3)%4
    test=np.flatnonzero(folds==f)
    train=np.flatnonzero((folds!=f)&(folds!=v))
    aux=np.flatnonzero(folds==v)
    rng=np.random.default_rng([827,seed,f])
    # Find a 33/33 partition of whole ordinary functions. No score used.
    u,group=np.unique(near[aux,:16],axis=0,return_inverse=True)
    group=group.ravel()
    for _ in range(100000):
        pick=np.isin(group,rng.permutation(len(u))[:8])
        if pick.sum()==33:break
    else:raise ValueError('no group partition')
    if rng.random()<.5:pick=~pick
    ids=[train,aux[pick],aux[~pick],test]
    assert list(map(len,ids))==[132,33,33,66]
    assert len(set(np.concatenate(ids)))==264
    assert sum(len(set(map(tuple,near[ix,:16]))) for ix in ids)==68
    return ids

def plan(seed,f):
    near,far,folds=data()
    check(near,far)
    ids=partition(near,seed,f)
    orders,batches,_=schedule(seed,f,near[ids[0]])
    rng=np.random.default_rng([377,seed,f])
    first=rng.integers(32,size=(LESSONS,BATCH))
    aux_first=rng.integers(32,size=(LESSONS,66))
    test_first=rng.integers(32,size=(REPS,len(ids[3])+len(far)))
    return near,far,ids,orders,batches,first,aux_first,test_first

def assess(net,table,start,j):
    # The observer sees only the answers to its own queries.
    _,_,seen,log=ask(net,table,start,j==0)
    wrong=(((log>=0)!=(table>0)) & ~seen).sum(1)
    return wrong

def common_score(net,table,q):
    out=net.predict(q,table[:,q])
    free=np.ones(32,bool);free[q]=False
    miss=(((out>=0)!=(table>0))&free).sum(1)
    return (miss==0).sum(),miss.sum()

def train_once(pair,tours,y,who):
    errors=[]
    for j,net in enumerate(pair):
        other=(who==2-j)[None,:]
        qs,obs=[np.where(other,tours[1-j][k],tours[j][k]) for k in range(2)]
        log=practice(net,qs,obs,y)
        errors.append((((log>=0)!=(y>0)) & unseen(qs)).sum(1)/16)
    return np.stack(errors,axis=1)

def branches(pair,tours,y):
    # Teacher follows its own questions, hence is identical to its self-study copy.
    # Only two possible successor states for each student are needed.
    nexts=[]
    for j,net in enumerate(pair):
        branch=[]
        for src in [j,1-j]:
            tmp=copy.deepcopy(net)
            practice(tmp,*tours[src],y)
            branch.append(tmp)
        nexts.append(branch)
    return nexts

def evaluate_branches(branches_,table,start):
    # Index dimensions: student H/A, self/peer, problem
    return np.array([[assess(net,table,start,j) for net in branch] for j,branch in enumerate(branches_)],dtype='u1')

def impact(scores):
    # Positive means more exact solutions than self-study. Reverse to teacher order H,A.
    exact=(scores==0).sum(2)
    return (exact[:,1]-exact[:,0])[::-1]

def evaluate_frozen(pair,test,q,firsts):
    out=[]; paths=[]
    for row in firsts:
        pred,path=exam(pair,test,q,row)
        out.append(np.packbits(pred,axis=-1))
        paths.append(path)
    return np.stack(out),np.stack(paths)

def simulate(job):
    dest,seed,f=job
    near,far,ids,orders,batches,first,aux_first,test_first=plan(seed,f)
    train,selection,audit=[near[i]*2.-1 for i in ids[:3]]
    initial=[Observer(12,False,[71,seed,f]),Observer(64,True,[83,seed,f])]
    for t in range(WARM):step(initial,orders[t],train[batches[t]],'-',.4)
    log={}
    finished=[]
    for arm in ARMS:
        pair=copy.deepcopy(initial)
        forecasters=[Forecaster(),Forecaster()]
        estimate=np.zeros(2)
        roles=[]; scorelog=[]; checklog=[]; own=[]; before=[]
        if arm=='permute':
            rng=np.random.default_rng([775,seed,f])
            roleplan=np.concatenate([rng.permutation(z) for z in log['gain'][:,0].reshape(-1,20)])
        for t in range(0 if arm=='pre' else LESSONS):
            k=t+WARM
            y=train[batches[k]]
            start=first[t]
            if arm in ('old','oldBatch'):
                who,vote,est,keys=choose(pair,forecasters,start,y[np.arange(BATCH),start])
                if arm=='oldBatch':
                    # Average each network's predicted error across the 64 cases,
                    # then ask both which teacher they recommend.
                    d=est[:,:,1].mean(0)-est[:,:,0].mean(0)
                    who=np.full(BATCH,1 if np.all(d>0) else 2 if np.all(d<0) else 0)
            elif arm=='gain':
                before.append(estimate.copy())
                who=np.full(BATCH,winner(estimate))
            elif arm=='permute':who=np.full(BATCH,roleplan[t])
            elif arm!='trial':who=np.full(BATCH,'-HA'.index(role(arm,t)))
            # Generate the two candidate paths using current weights only.
            tours=[ask(m,y,start,j==0)[:2] for j,m in enumerate(pair)]
            if arm in ('gain','trial'):
                options=branches(pair,tours,y)
                counts=evaluate_branches(options,selection,aux_first[t,:33])
                delta=impact(counts)
                if arm=='trial':who=np.full(BATCH,winner(delta))
                # Decision already fixed. Audit data do not flow into either selector.
                scorelog.append(counts)
                own.append([common_score(net,audit,orders[k]) for net in pair])
                checklog.append(evaluate_branches(options,audit,aux_first[t,33:]))
                pair=[options[j][int(who[0]==2-j)] for j in range(2)]
                estimate=.9*estimate+.1*delta
            else:
                errors=train_once(pair,tours,y,who)
                if arm in ('old','oldBatch'):
                    for cal,fields in zip(forecasters,keys):cal.feedback(fields,errors)
            roles.append(who)
        if arm!='pre':log[arm]=np.array(roles,dtype='u1')
        if arm in ('gain','trial'):
            log[arm+'_val']=np.array(scorelog,dtype='u1')
            log[arm+'_audit']=np.array(checklog,dtype='u1')
            log[arm+'_own']=np.array(own,dtype='i2')
        if arm=='gain':log['estimate']=np.stack(before)
        assert all(net.t==(WARM if arm=='pre' else WARM+LESSONS) for net in pair)
        finished.append(pair)
    # Sealed test inputs not passed to the training loop.
    target=np.vstack((near[ids[-1]],far))
    pred,paths=zip(*(evaluate_frozen(pair,target,orders[-1],test_first) for pair in finished))
    log.update(pred=np.stack(pred),paths=np.stack(paths),q=orders[-1],first=test_first)
    if seed==f==0:
        for i,pair in enumerate(finished):
            for j,m in enumerate(pair):
                for k in ('w','v'):log[f'{ARMS[i]}_{j}_{k}']=getattr(m,k)
    fn=f's{seed:02d}_f{f}.npz'
    np.savez_compressed(Path(dest)/fn,train_ids=ids[0],val_ids=ids[1],audit_ids=ids[2],ids=ids[3],**log)
    return fn

def jobs(dest):return [(str(dest),s,f) for s in range(N) for f in range(4)]
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',default='raw');p.add_argument('--workers',type=int,default=6)
    p.add_argument('--smoke',action='store_true')
    a=p.parse_args(); Path(a.out).mkdir(exist_ok=True,parents=True)
    work=jobs(a.out)
    if a.smoke:work=work[:1]
    t=time.monotonic()
    with mp.Pool(a.workers) as pool:
        for i,fn in enumerate(pool.imap_unordered(simulate,work)):
            print(i+1,fn,round(time.monotonic()-t,2),flush=True)
