"""Systematic alternate search of the same expression grammar after GP."""
import argparse
import csv
import hashlib
import tempfile
from pathlib import Path
import numpy as np
from experiment import REG, R, render, simulator, dump, save_csv

def candidates(budget):
    # Values at every legal register combination, including w=-R..R.
    # At most six terminal occurrences. 12**6 fits in a signed 32-bit integer.
    pool=[[(c,arr.astype(np.int32)) for c,arr in REG.items()]]
    def fingerprint(arr):
        return hashlib.blake2b(arr.tobytes(),digest_size=20).digest()
    seen={fingerprint(x) for _,x in pool[0]}
    yield 0,pool[0]
    for cost in range(1,budget+1):
        d=[]
        for i in range((cost+1)//2):
            j=cost-i-1
            for a,x in pool[i]:
                for b,y in pool[j]:
                    for s,v in [('+'+a+b,x+y),('-'+a+b,x-y),('-'+b+a,y-x),('*'+a+b,x*y)]:
                        h=fingerprint(v)
                        if h not in seen:
                            seen.add(h)
                            d.append((s,v))
        pool.append(d)
        yield cost,d

def explore(out,slow):
    out.mkdir(exist_ok=True,parents=True)
    totals=[]
    winning=None
    memo=set()
    with tempfile.TemporaryDirectory() as td:
        loss=simulator(td,slow)
        for cost,items in candidates(5):
            n=0
            best=None
            for s,x in items:
                key=np.clip(x,-R,R).astype(np.int8).tobytes()
                if key in memo:
                    continue
                memo.add(key)
                n+=1
                val=loss(s)
                candidate=(val,cost,s)
                if best is None or candidate<best:
                    best=candidate
            if winning is None or best<winning:
                winning=best
            totals.append({'arithmetic_ops':cost,'new_unsaturated':len(items),
                           'new_programs':n,'cumulative':len(memo),'prefix':winning[2],
                           'program':render(winning[2]),'loss':winning[0]})
            print(totals[-1],flush=True)
            save_csv(out/'systematic.csv',totals)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,default=Path("results"))
    p.add_argument('--slow',action="store_true")
    args=p.parse_args()
    explore(args.out,args.slow)
