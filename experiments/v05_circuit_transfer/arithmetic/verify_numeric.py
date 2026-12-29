"""Independent checks for fixed seed samples, and full CSV accounting."""
import csv
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import random
ROOT=Path(__file__).resolve().parent
def read(name):
    with (ROOT/name).open(encoding='utf8') as h:
        return list(csv.DictReader(h))
records=read('numeric_trials.csv')
summaries=read('numeric_summary.csv')
group=defaultdict(list)
mapping={}
for r in records:
    task,arm=r['task'],r['arm']
    key=task,int(r['k']),arm
    r={i:int(j) for i,j in r.items() if i not in ['task','arm']}
    group[key].append(r)
    mapping[task,key[1],arm,r['seed']]=r
assert len(records)==len(mapping)==7*256*3*5
assert len(group)==len(summaries)==105
for r in summaries:
    rs=group[r['task'],int(r['k']),r['arm']]
    assert len(rs)==int(r['papers'])==256
    total=sum(v['tests'] for v in rs)
    assert total==int(r['tests'])
    for item in ['lsb','first','word']:
        assert float(r[item])==sum(v[item+'_hits'] for v in rs)/total
    for item,key in [('unique',lambda v:v['viable']==1),('ge80',lambda v:v['word_hits']*5>=4*v['tests']),
                     ('trigger',lambda v:v['witness_at']>0)]:
        assert float(r[item])==sum(key(v) for v in rs)/256
def execute(task,seed):
    u=1 if task=='neg' else 2
    n=2**(u+1)
    gen=random.Random(137127+seed)
    words=gen.sample(range(256**u),256 if u==1 else 264)
    pool=words[8:]
    assert not set(pool)&set(words[:8])
    t=2**n
    tie=random.Random(137127+900000+seed).sample(range(t*2),t*2)
    def target(x):
        a=x%256
        b=x//256
        return {'add':a+b,'sub':a-b,'neg':-a}[task]%256
    def rollout(x,h):
        state=0
        for i in (range(8) if h<t else range(7,-1,-1)):
            raw=((x>>i)%2)+(2*((x>>(i+8))%2) if u==2 else 0)
            s=state*(2**u)+raw
            yield s,i
            state=(h>>s)%2
    def features(s):
        z=[s//(2**j)%2 for j in range(u+1)]
        return [1]+z+[v for a,b in combinations(z,2) for v in (a*b,max(a,b))]
    candidates={h:{} for h in range(t*2)}
    for k,x in enumerate(words[:8],1):
        for h,tab in list(candidates.items()):
            for s,i in rollout(x,h):
                y=target(x)//(2**i)%2
                if s in tab and tab[s]!=y:
                    del candidates[h];break
                tab[s]=y
        if k==7:continue
        selected=min(candidates,key=lambda h:tie[h])
        observed={}
        kept={}
        activation=0
        w=[0]*len(features(0))
        for j,a in enumerate(words[:k]):
            for step,(s,i) in enumerate(rollout(a,selected),1):
                b=target(a)//(2**i)%2
                # Independent criterion on viable paths. Positive below a negative.
                observed[s]=b
                if not activation and any(x&z==x for x,r in observed.items() for z,f in observed.items() if r==1 and f==0):
                    activation=8*j+step
                if activation:kept[s]=b
                feat=features(s)
                predicted=int(sum(i*j for i,j in zip(feat,w))>0)
                w=[min(12,max(-12,a+(b-predicted)*f)) for a,f in zip(w,feat)]
        raw={s:int(sum(a*b for a,b in zip(w,features(s)))>0) for s in range(n)}
        for key,table in [('lookup',observed),('oracle_terms',observed),('silent',{}),('raw_v04',raw),('joint',kept if activation else raw)]:
            r=mapping[task,k,key,seed]
            assert r['viable']==len(candidates)
            assert r['witness_at']==activation
            assert r['direction']*t+r['transition']==selected
            score=first=0
            for z in pool:
                out=sum(table.get(s,0)*(2**i) for s,i in rollout(z,selected))
                score+=int(out==target(z))
                first+=int(out%2==target(z)%2)
            assert r['word_hits']==score
            assert r['lsb_hits']==first
            assert r['first_hits']==(first if selected<t else 0)
for task in ['add','sub','neg']:
    for seed in (0,1,7,21,98,179,255):execute(task,seed)
print('Numeric validation passed for 26,880 records, 105 summaries, 735 independent test rows.')
