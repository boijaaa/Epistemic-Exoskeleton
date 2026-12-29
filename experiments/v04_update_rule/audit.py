"""Cross-check the update and replay trajectories independently of the search scorer."""
import argparse
import csv
from itertools import product
from pathlib import Path
import json
import random
import numpy as np
from experiment import (MASTER, R, POP, TRAIN_EPOCHS, compile_program, dump, initial,
                        save_csv, signals, simulate, task_bank, shuffled_epochs)
from evaluate import sets
from extra import read_winners, table


def readcsv(path):
    with path.open(encoding='utf-8',newline='') as f:
        return list(csv.DictReader(f))


def require(flag,message):
    if not flag:
        raise ValueError(message)


def audit(out):
    method=read_winners(out)
    record={}
    a,b=task_bank()
    require(not set(map(tuple,a)) & set(map(tuple,b)), 'overlap')
    require((len(a),len(b))==(32,186),'partition')
    z=signals(3)
    feed=shuffled_epochs(MASTER+1,8,len(a),TRAIN_EPOCHS)
    traj=readcsv(out/'evolution.csv')
    syslog=readcsv(out/'systematic.csv')
    winner=min([r for r in traj if r['generation']=='80' and r['mode']=='evolve'],
               key=lambda r:int(r['loss']))
    selected=winner['seed']
    record['gp_selected_by_training']=int(selected)
    for arm,s in method.items():
        require(np.array_equal(table(s,R),compile_program(s)), 'table')
        loss=0
        per_epoch=[0]*TRAIN_EPOCHS
        # Direct equations for the *reported* winners, only for verification.
        for task,order in zip(a.tolist(),feed.tolist()):
            w=[0]*10
            for k,idx in enumerate(order):
                features=z[idx].tolist()
                p=int(sum(x*t for x,t in zip(features,w))>0)
                e=int(p!=task[idx])
                loss+=e
                per_epoch[k//8]+=e
                if e:
                    for i,x in enumerate(features):
                        if arm=='systematic':
                            delta=(task[idx]-p)*x
                        else:
                            delta={0:(-1,1),1:(2,-1)}[p][x]
                        w[i]=max(-R,min(R,w[i]+delta))
        expected=int(syslog[-1]['loss']) if arm=='systematic' else int(winner['loss'])
        require(loss==expected, f'check learned equation: {arm}')
        record[arm+'_loss']=loss
        record[arm+'_by_epoch']=per_epoch
    # No C accelerator or target rule in these replays.
    for r in syslog + [r for r in traj if r['generation']=='80']:
        _,loss=simulate(r['prefix'],z,a,feed)
        require(loss==int(r['loss']), 'training replay')
    checks=[]
    banks=list(sets())
    for r in traj:
        if r['mode']!='evolve' or r['seed']!=selected:
            continue
        scores=[]
        for n,z,y,seq in banks:
            w,_=simulate(r['prefix'],z,y,seq)
            scores.append(int(((w@z.T>0)==y).all(axis=1).sum()))
        checks.append(dict(generation=r['generation'],loss=r['loss'],program=r['program'],
                           n1=scores[0],n2=scores[1],n3=scores[2]))
    save_csv(out/'lineage.csv',checks)
    ro=readcsv(out/'operators.csv')
    for item in ro:
        state=list(map(int,item['state'].split()))
        zz=signals(int(item['n'])).tolist()
        actual=''.join('1' if sum(w*v for w,v in zip(state,xx))>0 else '0' for xx in zz)
        require(actual==item['predicted'] and int(actual==item['target'])==int(item['exact']), 'operator')
    for r in readcsv(out/'xor8.csv'):
        w=np.array(list(map(int,r['state'].split())))
        target=np.array([((i>>int(r['a']))&1)^((i>>int(r['b']))&1) for i in range(256)])
        correct=(signals(8)@w>0)==target
        rng=random.Random(int(r['seed']))
        va,vb,_=rng.sample(range(8),3)
        require((va,vb)==(int(r['a']),int(r['b'])),'variable selection')
        order=rng.sample(range(256),256)
        require(int(correct.all())==int(r['exact256']), '8-bit exact')
        require(int(correct[order[:int(r['n'])]].all())==int(r['fit']), '8-bit fit')
        if r['correct128']:
            require(int(correct[order[128:]].sum())==int(r['correct128']), '8-bit holdout')
    record['verified_operator_rows']=len(ro)
    record['verified_xor8_rows']=len(readcsv(out/'xor8.csv'))
    dump(out/'audit.json',record)
    print(record)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,default=Path('results'))
    audit(p.parse_args().out)
