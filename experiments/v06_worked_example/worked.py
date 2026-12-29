"""One worked problem. Frozen v0.5 learner; only the information on the study sheet varies."""
import csv
import random
from pathlib import Path
from collections import defaultdict,Counter
import numpy as np
from archive import numeric as v5

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'results'
MODES=('answer','order','between','worked')
TASKS=('add','sub','neg')
def examples(task,words):
    """Emit a visible LSB-to-MSB calculation. NEG uses 0 minus the operand."""
    c=np.zeros_like(words)
    steps=[]
    out=np.zeros_like(words)
    for j in range(8):
        a,b=(words>>j)&1,(words>>(j+8))&1
        if task=='neg':a,b=np.zeros_like(a),a
        v=a+b+c if task=='add' else a-b-c
        y=v&1
        new=((v>=2) if task=='add' else (v<0)).astype(np.int32)
        assert np.all(v==y+(2 if task=='add' else -2)*new)
        out|=y<<j
        steps.append((j,a,b,c,v,y,new))
        c=new
    assert np.array_equal(out,v5.answers(task,words))
    return steps
def classic_sample(task,seed):
    return v5.sample(task,seed)
def eval_words(task,query,truth,q,d,g,table):
    pp=np.zeros_like(query)
    st=np.zeros_like(query)
    prev=np.arange(len(query))[:,None]
    for s in range(8):
        position=np.where(d[:,None]==0,s,7-s)
        b=(query>>position)&1
        if q==3:b|=((query>>(position+8))&1)<<1
        signal=st*(1<<(q-1))+b
        st=(g[:,None]>>signal)&1
        pp|=table[prev,signal].astype(np.int32)<<position
    lsb=((pp^truth)&1)==0
    return (pp==truth).sum(1),lsb.sum(1),(((pp[:,:,None]>>np.arange(8))&1)==((truth[:,:,None]>>np.arange(8))&1)).sum((1,2))
def block(task,records,seed_ids,depth=1):
    q=2 if task=='neg' else 3
    witnesses,terms,op=v5.generate(q)
    assert op=='10'
    L=2**q;T=1<<L;H=2*T
    B=len(records);M=B*H
    tr,ts=[np.asarray(a,dtype=np.int32) for a in zip(*records)]
    label=v5.answers(task,tr[:,:depth])
    true=v5.answers(task,ts)
    base=v5.v4.signals(q)
    direction=np.tile(np.arange(H)//T,B)
    trans=np.tile(np.arange(H)%T,B)
    rank=np.array([random.Random(v5.SEED+900000+i).sample(range(H),H) for i in seed_ids])
    raw=np.zeros((M,base.shape[1]),np.int8)
    cold=np.zeros((M,L),np.int8)
    kept=cold.copy()
    history=np.zeros(M,np.uint32)
    conflict=np.zeros(M,bool)
    missing_between=np.zeros(M,bool)
    missing_all=np.zeros(M,bool)
    backwards=direction.astype(bool)
    trigger=np.zeros(M,np.int16)
    results=[]
    for it in range(depth):
        word=np.repeat(tr[:,it],H)
        y=np.repeat(label[:,it],H)
        sheet=examples(task,tr[:,it])
        state=np.zeros(M,np.int32)
        for j in range(8):
            pos=np.where(direction==0,j,7-j)
            digit=(word>>pos)&1
            if q==3:digit|=((word>>(pos+8))&1)<<1
            signal=(state<<(q-1))|digit
            state=(trans>>signal)&1
            # Direction and observed carry/borrow are separate, nested filters.
            bad=state!=np.repeat(sheet[j][-1],H)
            if j<7:missing_between|=bad
            missing_all|=bad
            bit=(y>>pos)&1
            entry=signal*2+bit
            conflict|=((history>>(entry^1))&1)!=0
            active=(history&witnesses[entry])!=0
            jump=(trigger==0)&active
            trigger[jump]=it*8+j+1
            # Extra treatment only. Use the local observations already held
            # for conflict detection. Do not replay any past examples.
            kept[jump]=((history[jump,None]>>(2*np.arange(L)+1))&1)
            history|=(1<<entry).astype(np.uint32)
            raw=v5.step(raw,base[signal],bit)
            cold=v5.step(cold,terms[signal]*(trigger[:,None]>0),bit)
            kept=v5.step(kept,terms[signal]*(trigger[:,None]>0),bit)
        k=it+1
        prev=H
        for arm,invalid in zip(MODES,[conflict,conflict|backwards,conflict|backwards|missing_between,conflict|backwards|missing_all]):
            rank2=np.where(invalid.reshape(B,H),H,rank)
            pick=rank2.argmin(1)+np.arange(B)*H
            count=(rank2<H).sum(1)
            assert np.all((count>0)&(count<=prev))
            prev=count
            d=direction[pick];g=trans[pick]
            activated=trigger[pick]>0
            rawtable=raw[pick].astype(int)@base.T>0
            coldtable=cold[pick].astype(int)@terms.T>0
            lookup=(history[pick,None]>>(np.arange(L)*2+1))&1
            covered=(((history[pick,None]>>(np.arange(L)*2))&3)>0)
            joint=np.where(activated[:,None],coldtable,rawtable)
            retained=np.where(activated[:,None],kept[pick].astype(int)@terms.T>0,rawtable)
            assert np.array_equal(retained[activated],lookup[activated])
            if arm=='worked':assert np.all(count==(1<<(L-covered.sum(1))))
            for learner,tab in [('joint',joint),('retained',retained),('lookup',lookup)]:
                hits,lsb,bits=eval_words(task,ts,true,q,d,g,tab)
                fit,_,_=eval_words(task,tr[:,:k],label[:,:k],q,d,g,tab)
                for i,seed in enumerate(seed_ids):
                    results.append(dict(task=task,k=k,seed=seed,mode=arm,learner=learner,
                         first_example=int(tr[i,0]),tests=ts.shape[1],viable=int(count[i]),
                         direction=int(d[i]),transition=int(g[i]),covered=int(covered[i].sum()),
                         witness_at=int(trigger[pick[i]]),from_study=int(fit[i]),
                         first_hits=int(lsb[i]) if d[i]==0 else 0,lsb_hits=int(lsb[i]),
                         bit_hits=int(bits[i]),word_hits=int(hits[i]),
                         ge80=int(5*hits[i]>=4*ts.shape[1])))
    return results
def grouped(rows):
    groups=defaultdict(list)
    for r in rows:groups[r['task'],r['k'],r['mode'],r['learner']].append(r)
    agg=[]
    for (task,k,mode,learner),rr in groups.items():
        n=len(rr);tests=sum(r['tests'] for r in rr)
        vals=lambda key:sum(r[key] for r in rr)
        base=groups[task,k,'answer',learner]
        change=np.asarray([(r['word_hits']-a['word_hits'])/a['tests'] for r,a in zip(rr,base)])
        assert all(a['seed']==r['seed'] for r,a in zip(rr,base))
        boot=np.random.default_rng(617).choice(change,(5000,n),replace=True).mean(1)
        lo,hi=np.quantile(boot,[.025,.975])
        agg.append(dict(task=task,k=k,mode=mode,learner=learner,sets=n,tests=tests,
            fixed_transition=sum(r['viable']==1 for r in rr),full_coverage=sum(r['covered']==(4 if task=='neg' else 8) for r in rr),
            study_recalled=sum(r['from_study']==k for r in rr),first=vals('first_hits')/tests,
            bit=vals('bit_hits')/(8*tests),hits=vals('word_hits'),word=vals('word_hits')/tests,ge80_sets=vals('ge80'),
            gain=change.mean(),lower=lo,upper=hi,better=int((change>0).sum()),worse=int((change<0).sum()),tie=int((change==0).sum())))
    return agg
def run():
    OUT.mkdir(exist_ok=True)
    trials=[];worked=[]
    for task in TASKS:
        for start in range(0,256,32):
            ss=list(range(start,start+32));records=[classic_sample(task,r) for r in ss]
            trials.extend(block(task,records,ss,4))
        v={'add':86+(15<<8),'sub':101+(15<<8),'neg':6}[task]
        worked.extend(block(task,[([v],[x for x in range(256 if task=='neg' else 65536) if x!=v])],[0],1))
    saved={}
    with (ROOT/'archive/numeric_trials.csv').open(encoding='utf8') as f:
        for r in csv.DictReader(f):
            if r['arm'] in ('joint','lookup') and int(r['k'])<=4:
                saved[r['task'],int(r['k']),r['arm'],int(r['seed'])]=r
    matched=0
    for r in trials:
        if r['mode']=='answer' and r['learner']!='retained':
            src=saved[r['task'],r['k'],r['learner'],r['seed']]
            for key in ('tests','viable','direction','transition','witness_at','lsb_hits','first_hits','word_hits'):
                assert r[key]==int(src[key]),(r,key)
            matched+=1
    assert matched==len(saved)==3*4*2*256
    summary=grouped(trials)
    for name,rows in [('trials',trials),('summary',summary),('chosen',worked)]:
        v5.v4.save_csv(OUT/(name+'.csv'),rows)
    print('Reproduced v0.5',matched)
    for r in summary:
        if r['learner']=='retained' and r['mode'] in ['answer','worked']:
            print(r['task'],r['k'],r['mode'],r['learner'],*[round(r[x],4) for x in ['first','word','lower','upper']],r['ge80_sets'],r['study_recalled'])
if __name__=='__main__':run()
