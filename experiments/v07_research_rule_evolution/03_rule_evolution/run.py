"""Prequential test, held-out evaluation, counterfactual probes and controls."""
import gzip, csv, json, os, hashlib, random, io
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from statistics import mean
import numpy as np
from learner import Inducer,warn,NAMES
from world import make,sequence,order,KEYS,PAIRS,ROOT,source
OUT=ROOT/'results'
OUT.mkdir(exist_ok=True)

def write(filename,rows):
    path=OUT/(filename+'.csv')
    with path.open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys(),lineterminator='\n')
        w.writeheader();w.writerows(rows)
def jsonwrite(name,obj):
    (OUT/(name+'.json')).write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n',encoding='utf8')

def name(rep,clause,anon=False):
    i,j,k=clause
    cols=order(rep)
    if anon:return f'x{i:02d}{NAMES[k]}x{j:02d}'
    return KEYS[cols[i]]+NAMES[k]+KEYS[cols[j]]
def dump(rep,state,anon=False):
    cols=order(rep)
    labels=(['x%02d'%j for j in range(24)] if anon else [KEYS[c] for c in cols])
    return '|'.join(labels[i]+NAMES[k]+labels[j] for i,j,k in state)
def mechanism(rep,state):
    pairs={frozenset(p):lab for lab,p in PAIRS.items()}
    cols=order(rep)
    return {pairs.get(frozenset((cols[i],cols[j])),'other') for i,j,k in state}
def record(fn,batch):
    truth=miss=hold=total=0
    for x,y,z in batch:
        h=fn(x)
        truth+=y
        miss+=int(y and not h)
        hold+=int(h and not y)
        total+=1
    return dict(n=total,bad=truth,miss=miss,false_alarm=hold,err=miss+hold)
def probe(rep,fn,inputs):
    # Keep the observed report identical except for one raw field.
    idx=order(rep)
    pairs=[(idx.index(i),idx.index(j)) for i,j in list(PAIRS.values())[:4]]
    effects=Counter()
    for x,y,_ in inputs:
        x=list(x)
        for i,j in pairs:x[j]=x[i]
        base=fn(tuple(x))
        effects['base']+=base
        for a,((i,j),lab) in enumerate(zip(pairs,list(PAIRS)[:4])):
            new=x.copy()
            if a==0:new[j]=4 if x[i]!=4 else 6
            elif a==1:new[j]=3-x[i]
            elif a==2:new[j]=x[i]//2
            else:new[j]=max(0,x[i]-1)
            out=fn(tuple(new))
            effects[lab]+=int(out and not base)
            effects['inverted']+=int(not out and base)
    return dict(samples=len(inputs),base=effects['base'],**{k:effects[k] for k in list(PAIRS)[:4]},inverted=effects['inverted'])

def run_one(rep):
    online=[]; trajectories=[]; final=[]; pairs=[]; control=[]
    for static in [False,True]:
        stream=sequence(rep,static)
        l=Inducer()
        noisy=Inducer()
        for t,batch in enumerate(stream):
            states=l.policies()
            if not static:states['shuffled']=noisy.policies()['segment']
            if static:states={'segment':states['segment']}
            for method,state in states.items():
                online.append(dict(rep=rep,env='AAA' if static else 'ABA',round=t+1,method=method,
                                   **record(lambda x:warn(state,x),batch)))
            X=[x for x,y,z in batch];Y=[y for x,y,z in batch]
            l.learn(X,Y)
            if not static:
                yy=Y.copy();random.Random(f'perm-{rep}-{t}').shuffle(yy)
                noisy.learn(X,yy)
            current=l.policies()['segment']
            meta=dict(rep=rep,env='AAA' if static else 'ABA',round=t+1)
            trajectories.append(dict(**meta,boundaries=','.join(str(s+1) for s in l.opt[-1][1][1:]),
                start=l.opt[-1][1][-1]+1,cost=l.opt[-1][0],size=len(current),
                clauses=dump(rep,current,True),meaning=dump(rep,current),
                signals=' '.join(sorted(mechanism(rep,current)))))
            if (t+1)%8:continue
            phase='A' if static or t!=15 else 'B'
            sets=l.policies()
            if not static:sets['shuffled']=noisy.policies()['segment']
            if static:sets={'segment':sets['segment']}
            for split in ('test','transfer'):
                held=make(rep,100+t,384,phase,split)
                for m,state in sets.items():
                    final.append(dict(**meta,method=m,split=split,**record(lambda x:warn(state,x),held)))
            # Same fixed, clean reference inputs for each checkpoint. No feedback.
            cf=make(rep,300,128,'A','test',rate=0)
            for m,state in sets.items():
                pairs.append(dict(**meta,method=m,**probe(rep,lambda x:warn(state,x),cf)))
    return online,trajectories,final,pairs

def calc(rows,keys):
    groups=defaultdict(Counter)
    for r in rows:
        key=tuple(r[k] for k in keys)
        for k in ['n','bad','miss','false_alarm','err']:groups[key][k]+=r[k]
    return [dict(zip(keys,key),**v,err_pct=100*v['err']/v['n']) for key,v in groups.items()]

def main():
    for line in (ROOT/'plan.sha256').read_text().splitlines():
        h,path=line.split()
        assert hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==h
    with ProcessPoolExecutor(max_workers=int(os.getenv('JOBS',6))) as pool:
        data=list(pool.map(run_one,range(24)))
    online,traj,final,pairs=[[r for rep in data for r in rep[j]] for j in range(4)]
    for name,rows in zip(('online','rules','unseen','probes'),(online,traj,final,pairs)):write(name,rows)
    records=calc(online,['env','method'])
    write('totals',records)
    write('by_round',calc(online,['env','method','round']))
    write('generalization',calc(final,['env','method','split','round']))
    details=[]
    for rep in range(24):
        p=[r for r in traj if r['rep']==rep and r['env']=='ABA' and not r['round']%8]
        u,v,w=[set(r['signals'].split()) for r in p]
        target={'budget','depth'}
        used=(u&target)
        restored=used&w-v
        identical=(set(p[0]['clauses'].split('|'))&set(p[2]['clauses'].split('|')))-set(p[1]['clauses'].split('|'))-{''}
        probes=[r for r in pairs if r['rep']==rep and r['method']=='segment' and r['env']=='ABA']
        a,b,c=probes
        exact=all(a[k]==c[k]==128 and b[k]==0 for k in target)
        btest=all(b[k]==128 and a[k]==c[k]==0 for k in ('sample','tally'))
        d={m:sum(r['err'] for r in online if r['rep']==rep and r['method']==m and r['env']=='ABA') for m in ('segment','append')}
        details.append(dict(rep=rep,at8=' '.join(sorted(u)),at16=' '.join(sorted(v)),at24=' '.join(sorted(w)),
            any_back=int(bool(restored)),both_back=int(restored==target),same_expression=int(bool(identical)),
            b_both=int({'sample','tally'}<=v),a_probe=int(exact),b_probe=int(btest),both_probes=int(exact and btest),
            gap_pp=100*(d['append']-d['segment'])/1536))
    write('cycle',details)
    print(records)
    print({k:sum(r[k] for r in details) for k in list(details[0])[4:]})
    print('Unchanged, checkpoints missing both original signals',sum(not ({'budget','depth'} & set(r['signals'].split())) for r in traj if r['env']=='AAA' and r['round'] in (8,16,24)))
    jsonwrite('columns',[dict(rep=r,keys=[KEYS[i] for i in order(r)]) for r in range(24)])
if __name__=='__main__':main()
