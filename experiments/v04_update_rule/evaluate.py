"""Separate evaluation: load only frozen programs; reset all weights per task."""
from itertools import product
import argparse, csv, json, random
from functools import lru_cache
from pathlib import Path
from statistics import median
from collections import defaultdict

import numpy as np
from experiment import (MASTER, R, TEST_EPOCHS, task_bank, shuffled_epochs, simulate,
                        signals, render, save_csv, dump, compile_program)


def bits(row):
    return ''.join(str(int(v)) for v in row)


def exact(w,z,y):
    prediction=(w @ z.T > 0)
    return (prediction==y).all(axis=1)


def sets():
    for n in (1,2,3):
        targets=(task_bank()[1] if n==3 else np.asarray(list(product((0,1),repeat=1<<n)),dtype=np.int8))
        orders=shuffled_epochs(MASTER+100+n,1<<n,len(targets),TEST_EPOCHS)
        yield n,signals(n),targets,orders


def transfer(path):
    with (path/'systematic.csv').open() as f:
        systematic=list(csv.DictReader(f))
    chosen=systematic[-1]['prefix']
    pop=json.loads((path/'methods.json').read_text())
    banks=list(sets())
    @lru_cache(None)
    def test(s,arm):
        r={}
        for n,z,y,stream in banks:
            w,_=simulate(s,z,y,stream,arm,MASTER+300+n)
            matched=exact(w,z,y)
            r['n'+str(n)]=int(matched.sum())
            if n==1:
                r['NOT']=int(matched[2])  # target outputs 1,0
            if n==2:
                r['XOR']=int(matched[6])  # 0,1,1,0
        return r

    transfer_rows=[]
    for record in pop:
        for arm,s in record.items():
            if arm!='seed':
                transfer_rows.append(dict(arm=arm,seed=record['seed'],prefix=s,program=render(s),**test(s,'normal')))
    for line in systematic[:-1]:
        s=line['prefix']
        transfer_rows.append(dict(arm='cost_'+line['arithmetic_ops'],seed='',prefix=s,program=render(s),**test(s,'normal')))
    for arm in ('normal','shuffle','silent','monotone'):
        transfer_rows.append(dict(arm=arm,seed='',prefix=chosen,program=render(chosen),**test(chosen,arm)))
    save_csv(path/'transfer.csv',transfer_rows)
    agg={}
    for arm in dict.fromkeys(row['arm'] for row in transfer_rows):
        sub=[r for r in transfer_rows if r['arm']==arm]
        agg[arm]=dict(runs=len(sub),NOT=sum(r['NOT'] for r in sub),XOR=sum(r['XOR'] for r in sub))
        for key in ('n1','n2','n3'):
            a=[r[key] for r in sub]
            agg[arm][key]=dict(total=sum(a),median=median(a),maximum=max(a),minimum=min(a))
    details=[]
    for n,z,y,stream in banks:
        for arm in ('normal','shuffle','silent','monotone'):
            w,_=simulate(chosen,z,y,stream,arm,MASTER+300+n)
            p=(w @ z.T > 0)
            for i in range(len(y)):
                details.append(dict(n=n,arm=arm,target=bits(y[i]),predicted=bits(p[i]),
                                    exact=int(np.all(p[i]==y[i])),state=' '.join(map(str,w[i]))))
    save_csv(path/'operators.csv',details)
    # Repeat in fresh presentation orders. Operators are identical to those in the first battery.
    stability=[]
    for k in range(30):
        for n,z,y,_ in banks:
            seq=shuffled_epochs(100000+3*k+n,1<<n,len(y),TEST_EPOCHS)
            w,_=simulate(chosen,z,y,seq)
            ok=exact(w,z,y)
            stability.append(dict(seed=k,n=n,hits=int(ok.sum()),total=len(y),
                                  NOT=int(ok[2]) if n==1 else '',XOR=int(ok[6]) if n==2 else ''))
    save_csv(path/'orders.csv',stability)
    agg['reorder']={str(n):[r['hits'] for r in stability if r['n']==n] for n in (1,2,3)}
    # Log a full two-variable learning curve, including every event and decision.
    n,z,y,stream=banks[1]
    lut=compile_program(chosen)
    w=np.zeros(z.shape[1],dtype=np.int16)
    trace=[]
    for i,q in enumerate(stream[6]):
        p=int(w @ z[q] > 0)
        e=int(p!=y[6,q])
        w=lut[p,e,z[q],w+R].astype(np.int16)
        trace.append(dict(t=i+1,query=int(q),prediction=p,miss=e,
                          state=' '.join(map(str,w)),operator=bits(w@z.T>0)))
    save_csv(path/'xor_trace.csv',trace)
    return chosen,agg


def eight(s,path):
    # New operators on eight wires. v0.1-v0.3 random variables and order.
    splits=[]
    target=[]
    indices=[]
    for k in range(200):
        rng=random.Random(k)
        a,b,c=rng.sample(range(8),3)
        splits.append(rng.sample(range(256),256))
        target.append([((x>>a)&1)^((x>>b)&1) for x in range(256)])
        indices.append([a,b])
    splits=np.array(splits,dtype=int)
    y=np.array(target,dtype=np.int8)
    z=signals(8)
    history=[]
    summary=[]
    for n in (32,128,256):
        orders=[]
        for i,ids in enumerate(splits):
            rng=random.Random(1000000+i)
            orders.append([x for _ in range(TEST_EPOCHS) for x in rng.sample(list(ids[:n]),n)])
        w,_=simulate(s,z,y,np.array(orders,dtype=int))
        match=np.take_along_axis((w@z.T>0)==y,splits,axis=1)
        for j in range(len(y)):
            history.append(dict(seed=j,a=indices[j][0],b=indices[j][1],n=n,
                                exact256=int(match[j].all()),fit=int(match[j,:n].all()),
                                correct128=int(match[j,128:].sum()) if n<=128 else '',
                                state=' '.join(map(str,w[j]))))
        summary.append(dict(n=n,fit=int(match[:,:n].all(axis=1).sum()),
                            exact256=int(match.all(axis=1).sum()),
                            correct128=int(match[:,128:].sum()) if n<=128 else None))
    save_csv(path/'xor8.csv',history)
    return summary


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,default=Path('results'))
    out=p.parse_args().out
    code,summary=transfer(out)
    summary['xor8']=eight(code,out)
    dump(out/'scores.json',summary)
    for arm in summary:
        print(arm,summary[arm])
