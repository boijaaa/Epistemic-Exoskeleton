"""Post-hoc checks. No further search for a method takes place here."""
import argparse
import csv
import json
from pathlib import Path
from itertools import product
import random

import numpy as np
from experiment import (R, MASTER, signals, shuffled_epochs, simulate, task_bank,
                        render, save_csv, dump, compile_program)
from evaluate import sets, bits


def read_winners(out):
    with (out/'evolution.csv').open() as f:
        gp=[r for r in csv.DictReader(f) if r['mode']=='evolve' and r['generation']=='80']
    # Selected exclusively from training mistake counts.
    win=min(gp,key=lambda r:(int(r['loss']),len(r['prefix']),r['prefix']))
    with (out/'systematic.csv').open() as f:
        bounded=list(csv.DictReader(f))[-1]
    return {'systematic':bounded['prefix'],'evolution':win['prefix']}


def table(s,cap):
    domain=np.array(list(product((0,1),(0,1),(0,1),range(-cap,cap+1))),dtype=np.int64).T
    reg=dict(zip('pexw',domain))
    reg['1']=np.ones_like(domain[0])
    def read(tokens):
        t=next(tokens)
        if t in reg:
            return reg[t]
        a=read(tokens)
        b=read(tokens)
        return {'+':np.add,'-':np.subtract,'*':np.multiply}[t](a,b)
    with np.errstate(over='raise'):
        u=read(iter(s))
    return np.clip(u,-cap,cap).reshape(2,2,2,cap*2+1).astype(np.int32)


def fitted(bank, checkpoints):
    z,y,order=bank
    rows=np.arange(len(y))
    sz=y.shape[1]
    u=np.zeros((len(y),z.shape[1]),np.int16)
    for t,x in enumerate(order.T,1):
        xs=z[x]
        pred=(np.sum(u*xs,axis=1)>0).astype(int)
        miss=(pred!=y[rows,x]).astype(int)
        u=checkpoints[pred[:,None],miss[:,None],xs,u+R].astype(np.int16)
        if t%sz==0:
            good=(u@z.T>0)==y
            yield t//sz,int(good.all(axis=1).sum())


def curves(out,winners):
    rows=[]
    for name,s in winners.items():
        lut=compile_program(s)
        for n,z,y,start in sets():
            rest=shuffled_epochs(MASTER+200+n,1<<n,len(y),48)
            orders=np.concatenate((start,rest),axis=1)
            for k,hits in fitted((z,y,orders),lut):
                rows.append(dict(method=name,n=n,epochs=k,hits=hits,total=len(y)))
    save_csv(out/'epochs.csv',rows)


def eight(out,winners):
    # Same 200 splits and revisit orders as evaluate.py, extended to 64 epochs.
    y=[]; splits=[]
    for seed in range(200):
        rng=random.Random(seed)
        a,b,_=rng.sample(range(8),3)
        splits.append(rng.sample(range(256),256))
        y.append([((x>>a)&1)^((x>>b)&1) for x in range(256)])
    y=np.asarray(y,dtype=np.int8)
    z=signals(8)
    splits=np.asarray(splits)
    rows=np.arange(200)
    records=[]
    for n in (32,128,256):
        orders=[]
        for i,ids in enumerate(splits):
            rng=random.Random(1000000+i)
            orders.append([x for _ in range(64) for x in rng.sample(list(ids[:n]),n)])
        orders=np.array(orders,dtype=int)
        for method,s in winners.items():
            for cap in (R,1024):
                lut=table(s,cap)
                w=np.zeros((200,z.shape[1]),dtype=np.int32)
                for k,ids in enumerate(orders.T,1):
                    xs=z[ids]
                    p=(np.sum(w*xs,axis=1)>0).astype(np.int32)
                    e=(p!=y[rows,ids]).astype(np.int32)
                    w=lut[p[:,None],e[:,None],xs,w+cap]
                    if k in (16*n,64*n):
                        right=np.take_along_axis((w@z.T>0)==y,splits,axis=1)
                        records.append(dict(method=method,cap=cap,n=n,epochs=k//n,
                                            fit=int(right[:,:n].all(axis=1).sum()),
                                            exact=int(right.all(axis=1).sum()),
                                            correct128=int(right[:,128:].sum()) if n<=128 else '',
                                            max_abs=int(np.max(np.abs(w)))))
                        print(records[-1],flush=True)
    save_csv(out/'capacity.csv',records)


def main(out):
    winners=read_winners(out)
    curves(out,winners)
    eight(out,winners)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,default=Path('results'))
    main(p.parse_args().out)
