"""One-pass numeric transfer using archived v0.3 witnesses and v0.4 programs."""
from pathlib import Path
import sys, csv, json, random
from itertools import product
import numpy as np

HERE=Path(__file__).resolve().parent
SRC=HERE.parent/'source'
sys.path[:0]=[str(SRC/'v03'),str(SRC/'v04')]
import engine as v3
import experiment as v4

CHECK=(1,2,3,4,5,6,8)
PAPERS=256
SEED=137127
BATCH=32
with (SRC/'v04/results/systematic.csv').open(encoding='utf-8') as f:
    prog=list(csv.DictReader(f))[-1]['prefix']
lut=v4.compile_program(prog)
# Sanity check against the documented rule. Training below uses the original LUT.
for p,e,x,w in product(range(2),range(2),range(2),range(-12,13)):
    assert lut[p,e,x,w+12]==min(12,max(-12,w+e*x*(1-2*p)))

def generate(q):
    # q input wires include the hidden state. Repeating wires pads to v0.3's
    # eight inputs without changing the AND/OR closure or introducing constants.
    L=2**q
    encode=lambda a:sum(((a>>(j%q))&1)<<j for j in range(8))
    witnesses=np.zeros(2*L,dtype=np.uint32)
    ops=set()
    for a,b in product(range(2*L),repeat=2):
        ids=[encode(a//2),encode(b//2)]
        log=list(v3.failures(ids,[a%2,b%2]))[-1]
        _,op=v3.induce(tuple(log))
        if len(op)==2:
            ops.add(op)
            witnesses[b]|=1<<a
    assert len(ops)==1
    op=ops.pop()
    # The basis builder is provided. A full conjunction of signed literals
    # is enabled for each local input, using the discovered unary gate.
    def conjunction(x,t):
        out=1
        for j in range(q):
            b=(x>>j)&1
            out&=b if t&(1<<j) else int(op[b])
        return out
    terms=np.array([[conjunction(x,t) for t in range(L)] for x in range(L)],np.int8)
    assert np.array_equal(terms,np.eye(L))
    return witnesses,terms,op

def answers(task,v):
    x=v&255
    if task=='neg':return (-x)&255
    y=v>>8
    return ((x+y) if task=='add' else (x-y))&255

def sample(task,r):
    N=256 if task=='neg' else 65536
    rng=random.Random(SEED+r)
    perm=rng.sample(range(N),256 if N==256 else 264)
    train=perm[:8]
    test=perm[8:]
    assert not set(train)&set(test)
    return train,test

def step(w,z,y):
    p=(np.sum(w*z,axis=-1)>0).astype(np.int8)
    e=(p!=y).astype(np.int8)
    return lut[p[:,None],e[:,None],z,w+v4.R]

def simulate(task,q,tables):
    witnesses,terms,op=tables
    L=2**q
    T=1<<L
    H=2*T
    base=v4.signals(q)
    testn=248 if task=='neg' else 256
    rows=[]
    for start in range(0,PAPERS,BATCH):
        data=[sample(task,r) for r in range(start,start+BATCH)]
        tr,ts=[np.asarray(g,dtype=np.int32) for g in zip(*data)]
        train_y=answers(task,tr)
        test_y=answers(task,ts)
        M=BATCH*H
        idx=np.arange(M)
        direction=np.tile(np.arange(H)//T,BATCH)
        trans=np.tile(np.arange(H)%T,BATCH)
        # Random, fixed tie order shared across tasks of the same arity and all arms.
        rank=np.array([random.Random(SEED+900000+r).sample(range(H),H)
                       for r in range(start,start+BATCH)])
        raw=np.zeros((M,base.shape[1]),np.int8)
        cold=np.zeros((M,L),np.int8)
        oracle=cold.copy()
        history=np.zeros(M,np.uint32)
        conflict=np.zeros(M,bool)
        trigger=np.zeros(M,np.int16)
        for t in range(8):
            state=np.zeros(M,dtype=np.int32)
            word=np.repeat(tr[:,t],H)
            solution=np.repeat(train_y[:,t],H)
            for j in range(8):
                pos=np.where(direction==0,j,7-j)
                digit=(word>>pos)&1
                if q==3:digit|=((word>>(pos+8))&1)<<1
                signal=(state<<(q-1))|digit
                state=(trans>>signal)&1
                y=(solution>>pos)&1
                entry=signal*2+y
                conflict |= ((history>>(entry^1))&1)!=0
                active=(history&witnesses[entry])!=0
                trigger[(trigger==0)&active]=t*8+j+1
                history |= (1<<entry).astype(np.uint32)
                raw=step(raw,base[signal],y)
                now=terms[signal]
                oracle=step(oracle,now,y)
                cold=step(cold,now*(trigger[:,None]>0),y)
            k=t+1
            if k not in CHECK:continue
            rank2=np.where(conflict.reshape(BATCH,H),H,rank)
            assert (rank2.min(axis=1)<H).all()
            pick=rank2.argmin(axis=1)+np.arange(BATCH)*H
            count=(rank2<H).sum(axis=1)
            d=direction[pick];g=trans[pick]
            activated=trigger[pick]>0
            rawtable=raw[pick].astype(int)@base.T>0
            coldtable=cold[pick].astype(int)@terms.T>0
            warmtable=oracle[pick].astype(int)@terms.T>0
            lookup=(history[pick,None]>>(np.arange(L)*2+1))&1
            assert np.array_equal(warmtable,lookup)
            arms={'raw_v04':rawtable,'joint':np.where(activated[:,None],coldtable,rawtable),
                  'oracle_terms':warmtable,'lookup':lookup,
                  'silent':np.zeros_like(rawtable)}
            path=[]
            state=np.zeros_like(ts)
            for j in range(8):
                pos=np.where(d[:,None]==0,j,7-j)
                digit=(ts>>pos)&1
                if q==3:digit|=((ts>>(pos+8))&1)<<1
                signal=(state<<(q-1))|digit
                state=(g[:,None]>>signal)&1
                path.append((pos,signal))
            for arm,tab in arms.items():
                pred=np.zeros_like(ts)
                for pos,signal in path:
                    pred|=tab[np.arange(BATCH)[:,None],signal].astype(int)<<pos
                good=pred==test_y
                lsb=((pred^test_y)&1)==0
                for i in range(BATCH):
                    rows.append(dict(task=task,k=k,seed=start+i,arm=arm,tests=testn,
                        viable=int(count[i]),direction=int(d[i]),transition=int(g[i]),
                        witness_at=int(trigger[pick[i]]),lsb_hits=int(lsb[i].sum()),
                        first_hits=int(lsb[i].sum()) if d[i]==0 else 0,
                        word_hits=int(good[i].sum())))
    return rows

def summarize(rows):
    grouped={}
    for r in rows:grouped.setdefault((r['task'],r['k'],r['arm']),[]).append(r)
    data=[]
    for (task,k,arm),rs in grouped.items():
        n=sum(r['tests'] for r in rs)
        assert len(rs)==PAPERS
        hits=sum(r['word_hits'] for r in rs)
        assert all(0<=r['word_hits']<=r['lsb_hits']<=r['tests'] for r in rs)
        data.append(dict(task=task,k=k,arm=arm,papers=len(rs),tests=n,
                 trigger=sum(r['witness_at']>0 for r in rs)/len(rs),
                 unique=sum(r['viable']==1 for r in rs)/len(rs),
                 lsb=sum(r['lsb_hits'] for r in rs)/n,
                 first=sum(r['first_hits'] for r in rs)/n,
                 word=hits/n,ge80=sum(5*r['word_hits']>=4*r['tests'] for r in rs)/len(rs)))
    return data

if __name__=='__main__':
    tables={n:generate(n) for n in [2,3]}
    assert tables[2][2]==tables[3][2]=='10'
    rows=[]
    for task in ['add','sub','neg']:
        q=2 if task=='neg' else 3
        rows.extend(simulate(task,q,tables[q]))
        print(task,'complete',flush=True)
    data=summarize(rows)
    v4.save_csv(HERE/'numeric_trials.csv',rows)
    v4.save_csv(HERE/'numeric_summary.csv',data)
    for r in data:
        if r['k'] in (3,4,8) and r['arm'] not in ('silent','oracle_terms'):print(r)
