"""Probe the one-pass change of feature representation over ALL complete worked examples.
No test labels are used to select training examples or adjust the predictor.
"""
from worked import TASKS,ROOT,OUT,examples,v5,np
from itertools import product
def walk(task):
    q=2 if task=='neg' else 3
    L=1<<q
    vals=np.arange(256 if q==2 else 65536,dtype=np.int32)
    work=examples(task,vals)
    signals=[(s<<(q-1))+ (b if q==2 else a+2*b) for i,a,b,s,v,y,u in work]
    covered=np.bitwise_or.reduce([1<<s for s in signals])
    ids=np.nonzero(covered==(1<<L)-1)[0]
    W,terms,op=v5.generate(q)
    assert op=='10'
    n=len(ids)
    prior=np.zeros(n,np.uint32)
    on=np.zeros(n,int)
    cold=np.zeros((n,L),np.int8)
    preserve=cold.copy()
    history=np.zeros((n,L),np.int8)
    cached=np.zeros_like(cold)
    trans=np.zeros(n,int)
    mask_hist=[]
    for j,(_,a,b,s,v,y,new) in enumerate(work):
        x=signals[j][ids];z=y[ids]
        e=2*x+z
        change=(on==0)&((prior&W[e])!=0)
        on[change]=j+1
        # One change: copy existing 0/1 local facts into the new one-hot basis, no replay.
        preserve[change]=cached[change]
        prior|=(1<<e).astype(np.uint32)
        step=terms[x]*(on[:,None]>0)
        cold=v5.step(cold,step,z);preserve=v5.step(preserve,step,z)
        cached[np.arange(n),x]=z
        trans|=new[ids]<<x
        history[np.arange(n),x]=1
        mask_hist.append(np.sum(history,axis=1))
    assert np.all(on>0) and np.array_equal(history,np.ones_like(history))
    assert np.array_equal(preserve,cached)
    assert len(set(trans))==1
    def evaluate(z):
        # All paths pass through these truth tables. Evaluate each distinct table.
        answer=v5.answers(task,vals)
        count={}
        status=[]
        for i,r in enumerate(z):
            key=tuple(map(int,r))
            if key not in count:
                state=np.zeros_like(vals);out=np.zeros_like(vals)
                for j in range(8):
                    digit=(vals>>j)&1
                    if q==3:digit|=((vals>>(8+j))&1)<<1
                    x=(state<<(q-1))+digit
                    out|=np.asarray(r,dtype=np.int32)[x]<<j
                    state=(trans[i]>>x)&1
                count[key]=(out==answer)
            good=count[key]
            status.append((int(good.sum()-good[ids[i]]),int(good[ids[i]])))
        return status
    table=(cold.astype(int)@terms.T>0).astype(int)
    kept=(preserve.astype(int)@terms.T>0).astype(int)
    p1=evaluate(table);p2=evaluate(kept)
    rows=[]
    for ix,id0 in enumerate(ids):
        x,y=(int(id0)&255,int(id0)>>8) if q==3 else (0,int(id0))
        rows.append(dict(task=task,x=x,y=y,answer=int(v5.answers(task,int(id0))),encoded=int(id0),
                   tests=len(vals)-1,trigger=on[ix],dropped_entries=int((table[ix]!=kept[ix]).sum()),
                   recalled_joint=p1[ix][1],joint=p1[ix][0],retained=p2[ix][0]))
    assert all(r['retained']==len(vals)-1 for r in rows)
    assert len(rows)==(114 if q==2 else 144)
    print(task,len(rows),'v05 all correct',sum(r['joint']==len(vals)-1 for r in rows),
       'v05 ge80',sum(r['joint']>=(len(vals)-1)*.8 for r in rows),'min',min(r['joint'] for r in rows),
       'v05 mean',np.mean([r['joint']/(len(vals)-1) for r in rows]))
    return rows
if __name__=='__main__':
    rows=[r for task in TASKS for r in walk(task)]
    OUT.mkdir(exist_ok=True)
    v5.v4.save_csv(OUT/'full_coverage.csv',rows)
