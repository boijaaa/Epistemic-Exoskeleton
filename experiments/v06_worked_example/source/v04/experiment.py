"""Search for short state-update programs from cumulative prediction errors."""
from __future__ import annotations
import argparse
import csv
import ctypes
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

import numpy as np

R = 12
TERMS = 'wxpe1'
OPS = '+-*'
MAX_TREE = 21
POP = 96
GENERATIONS = 80
REPEATS = 24
TRAIN_EPOCHS = 8
TEST_EPOCHS = 16
MASTER = 4703
ROOT = Path(__file__).resolve().parent
TRAIN_SIZE = 32


def signals(n):
    """One intercept, raw wires, and both allowed gates on all wire pairs."""
    rows = []
    for x in range(1 << n):
        b = [(x >> j) & 1 for j in range(n)]
        rows.append([1] + b + [v for a,c in combinations(b, 2) for v in (a&c,a|c)])
    return np.asarray(rows,dtype=np.int8)


def full_support(n):
    size = 1 << n
    return [row for row in product((0,1),repeat=size)
            if all(any(row[x] != row[x ^ (1 << k)] for x in range(size))
                   for k in range(n))]


def task_bank():
    tasks = full_support(3)
    rng = random.Random(MASTER)
    rng.shuffle(tasks)
    return np.array(tasks[:TRAIN_SIZE], np.int8), np.array(tasks[TRAIN_SIZE:],np.int8)


def shuffled_epochs(seed, n, count, epochs):
    rng = random.Random(seed)
    return np.array([[x for _ in range(epochs) for x in rng.sample(range(n),n)]
                     for _ in range(count)],dtype=np.int8)


def random_program(rng, depth):
    if depth == 0 or rng.random()<0.25:
        return rng.choice(TERMS)
    return rng.choice(OPS) + random_program(rng, depth-1) + random_program(rng, depth-1)


def initial(rng):
    while True:
        s = random_program(rng,rng.randint(1,5))
        if len(s)<=MAX_TREE:
            return s


def stop(s,k):
    left = 1
    while left:
        left += 1 if s[k] in OPS else -1
        k += 1
    return k


def vary(rng,a,b):
    i = rng.randrange(len(a))
    j = rng.randrange(len(b))
    u = rng.random()
    if u < .48:
        new = b[j:stop(b,j)]
    elif u < .86:
        new = random_program(rng,rng.randrange(4))
    else:
        return a[:i]+rng.choice(OPS if a[i] in OPS else TERMS)+a[i+1:]
    child = a[:i]+new+a[stop(a,i):]
    return child if len(child)<=MAX_TREE else a


def render(s):
    if len(s)==1:
        return s
    j=stop(s,1)
    return '('+render(s[1:j])+s[0]+render(s[j:])+')'


# Compiling each candidate on the finite register domain is an execution
# optimization. Its outputs are determined solely by the sampled syntax.
DOM = np.array(list(product(range(2),range(2),range(2),range(-R,R+1))),dtype=np.int64).T
REG = dict(zip('pexw',DOM))
REG['1'] = np.ones_like(DOM[0])


@lru_cache(maxsize=25000)
def compile_program(s):
    stack = []
    for t in reversed(s):
        if t in OPS:
            a,b=stack.pop(),stack.pop()
            stack.append(a+b if t=='+' else a-b if t=='-' else a*b)
        else:
            stack.append(REG[t])
    assert len(stack)==1
    return np.clip(stack[0],-R,R).astype(np.int8).reshape((2,2,2,2*R+1))


def simulator(tempdir, slow=False):
    z = signals(3)
    targets,_ = task_bank()
    stream = shuffled_epochs(MASTER+1,8,len(targets),TRAIN_EPOCHS)
    if not slow and sys.platform != "win32":
        lib = Path(tempdir)/'fast.so'
        try:
            subprocess.run(['cc','-O3','-std=c99','-fPIC','-shared',str(ROOT/'fast.c'),'-o',str(lib)],
                           check=True)
            call=ctypes.CDLL(str(lib)).loss
            call.argtypes=[np.ctypeslib.ndpointer(dtype=np.int8,flags='C_CONTIGUOUS')]*4+[ctypes.c_int]*4
            call.restype=ctypes.c_int
            def loss(s):
                return call(compile_program(s),z,stream,targets,*stream.shape,z.shape[1],R)
            return loss
        except (OSError, subprocess.CalledProcessError):
            pass
    def loss(s):
        return simulate(s,z,targets,stream)[1]
    return loss


def simulate(s,z,y,orders,arm='normal',noise_seed=0):
    lut=compile_program(s)
    n,d=len(y),z.shape[1]
    weights=np.zeros((n,d),np.int16)
    rows=np.arange(n)
    losses=0
    if arm=='shuffle':
        rng=random.Random(noise_seed)
    # Every example, correct or incorrect, runs the same candidate program.
    for ids in orders.T:
        xs=z[ids]
        p=(np.sum(weights*xs,axis=1)>0).astype(int)
        e=(p!=y[rows,ids]).astype(int)
        losses+=int(e.sum())
        if arm=='silent':
            e.fill(0)
        elif arm=='shuffle':
            e=e[rng.sample(range(n),n)]
        weights=lut[p[:,None],e[:,None],xs,weights+R].astype(np.int16)
        if arm=='monotone':
            weights[:,1:]=np.maximum(weights[:,1:],0)
    return weights,losses


def evolve(seed,raw_loss,mode='evolve'):
    # All arms see the same number of program presentations. Random search
    # draws fresh trees and keeps the best. Permuted fitness is also selectable.
    rng=random.Random(10000+seed)
    other=random.Random(90000+seed)
    loss=lru_cache(maxsize=None)(raw_loss)
    pop=[initial(rng) for _ in range(POP)]
    first=pop[0]
    best=None
    history=[]
    for gen in range(GENERATIONS+1):
        err=[loss(p) for p in pop]
        if mode=='permuted':
            other.shuffle(err)
        ranked=sorted(zip(err,pop),key=lambda t:(t[0],len(t[1]),t[1]))
        if not best or (ranked[0][0],len(ranked[0][1]),ranked[0][1])<(best[0],len(best[1]),best[1]):
            best=ranked[0]
        history.append(dict(seed=seed,mode=mode,generation=gen,loss=loss(best[1]),
                            prefix=best[1],program=render(best[1]),unique=loss.cache_info().currsize))
        if gen==GENERATIONS:
            break
        if mode=='random_search':
            pop=[initial(rng) for _ in range(POP)]
            continue
        def select():
            return ranked[min(rng.randrange(POP) for _ in range(4))][1]
        new=[r[1] for r in ranked[:5]]
        while len(new)<POP:
            if rng.random()<.12:
                new.append(initial(rng))
            else:
                new.append(vary(rng,select(),select()))
        pop=new
    return best[1],first,history


def save_csv(path,rows):
    with path.open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)


def dump(path,info):
    path.write_text(json.dumps(info,sort_keys=True,indent=2)+'\n',encoding='utf-8')


def train(out,repeat,slow=False):
    out.mkdir(parents=True,exist_ok=True)
    history=[]
    methods=[]
    with tempfile.TemporaryDirectory() as td:
        loss=simulator(td,slow)
        for seed in range(repeat):
            chosen={'seed':seed}
            for arm in ['evolve','random_search','permuted']:
                winner,first,log = evolve(seed,loss,arm)
                history.extend(log)
                chosen[arm]=winner
                if arm=='evolve':
                    chosen['untrained']=first
                    chosen['initial_best']=log[0]['prefix']
            methods.append(chosen)
            print(seed,render(chosen['evolve']),loss(chosen['evolve']),loss(chosen['random_search']),flush=True)
    save_csv(out/'evolution.csv',history)
    dump(out/'methods.json',methods)
    a,b=task_bank()
    dump(out/'tasks.json',dict(train=a.tolist(),heldout=b.tolist()))


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',type=Path,default=Path('results'))
    parser.add_argument('--repeat',type=int,default=REPEATS)
    parser.add_argument('--slow',action='store_true')
    args=parser.parse_args()
    train(args.out,args.repeat,args.slow)
