from pathlib import Path
import csv, json, gzip
from collections import Counter, defaultdict
import numpy as np
from engine import POLICIES,SCHEDULES
D=Path('results')
def read(name):
    with gzip.open(D/(name+'.csv.gz'),'rt',encoding='utf-8') as h:
        return list(csv.DictReader(h))
def csvout(name,data):
    with (D/(name+'.csv')).open('w',encoding='utf-8',newline='') as h:
        w=csv.DictWriter(h,fieldnames=list(data[0]),lineterminator='\n')
        w.writeheader();w.writerows(data)
def hit(r,p,limit=6):
    return int(r['hits'][POLICIES.index(p)]=='1' and r[p].count('|')<limit)
def follow(r,p,limit):
    return int(int(r[p])<=limit)
def ci(blocks):
    v=np.array(list(blocks.values()),dtype=np.int64)
    g=np.random.default_rng(7123)
    if len(v)>500 and (v[:,1]==1).all():
        # Multinomial counts are exactly the ordinary case-bootstrap distribution.
        levels,n=np.unique(v[:,0],return_counts=True)
        b=g.multinomial(len(v),n/len(v),size=10000)
        pp=100*(b@levels)/len(v)
    else:
        b=v[g.integers(0,len(v),size=(10000,len(v)))].sum(1)
        pp=100*b[:,0]/b[:,1]
    return [float(x) for x in np.quantile(pp,[.025,.975])]
def compare(rows,a,b,f=hit,limit=6):
    pairs=Counter()
    blocks=defaultdict(lambda:[0,0])
    for r in rows:
        x,y=f(r,a,limit),f(r,b,limit)
        pairs[x,y]+=1
        t=blocks[r['seed']];t[0]+=x-y;t[1]+=1
    n=len(rows); w=pairs[1,0]; l=pairs[0,1]; z=pairs[1,1]
    lo,hi=ci(blocks)
    return dict(a=a,b=b,budget=limit,n=n,blocks=len(blocks),a_wins=w,b_wins=l,both=z,neither=pairs[0,0],
                hits_a=w+z,hits_b=l+z,diff_pp=100*(w-l)/n,lo=lo,hi=hi)
def selection():
    groups=defaultdict(list)
    for r in read('selection'):
        if r['initial']=='0': groups[r['seed']].append(r)
    held={p:sum(hit(r,p) for r in subsets['test'])/len(subsets['test']) for p in SCHEDULES}
    details=[]
    for seed,rows in groups.items():
        scores=[sum(int(r['hits'][j]) for r in rows)/len(rows) for j in range(32)]
        j=scores.index(max(scores));p=SCHEDULES[j]
        details.append(dict(seed=seed,n=len(rows),best=p,local=scores[j],confirm=held[p],base_local=scores[7],base_confirm=held['s07'],
                    adjusted=100*((scores[j]-scores[7])-(held[p]-held['s07']))))
    csvout('optimism',details)
    return {k:sum(i[k] for i in details)/len(details) for k in ['local','confirm','base_local','base_confirm','adjusted']}
def assess_witness(row,p):
    import random
    rng=random.Random(int(row['seed'])); bits=rng.sample(range(8),3 if row['split']=='test' else 4)
    ids=rng.sample(range(256),256)
    def value(x):
        return int(row['table'])>>sum(((x>>b)&1)<<i for i,b in enumerate(bits))&1
    seen=[(x,value(x)) for x in ids[:8]]
    for token in row[p].split('|'):
        x=int(token[1:4]);seen.append((x,value(x)))
    return [[x,y] for x,b in seen if b for y,a in seen if not a and (x&y)==x]
raw=read('traces')
subsets={}
for k in ('test','transfer','edge','middle'):
    subsets[k]=[r for r in raw if k in (r['split'],r['group']) and r['initial']=='0' and r['group']!='monotone']
summary=[];paired=[]; diagnostics={};examples=[]
for key,rows in subsets.items():
    total=sum(1 for r in raw if key in (r['split'],r['group']) and r['group']!='monotone')
    for i,p in enumerate(POLICIES):
        n=len(rows)
        successes=sum(hit(r,p) for r in rows)
        summary.append(dict(group=key,policy=p,n=n,hits=successes,rate=100*successes/n,
              mean_queries=sum(1+r[p].count('|') for r in rows)/n,initial=total-n,all_n=total,
              all_hits=total-n+successes,all_rate=100*(total-n+successes)/total))
    for a,b in [('free','cap3'),('strict_free','strict_cap3'),('alpha_free','alpha'),('beta','beta_cap3'),('learn','cap3'),('clock','cap3'),('s28','cap3')]:
        paired.append({'group':key,**compare(rows,a,b)})
    for t in (4,5):paired.append({'group':key,**compare(rows,'free','cap3',limit=t)})
    events=[r for r in rows if r['fork_step']]
    changed=[r for r in rows if [x[1:] for x in r['free'].split('|')]!=[x[1:] for x in r['cap3'].split('|')]]
    eq=[r for r in events if r['fork_new']=='1' and r['votes_free']==r['votes_cap']]
    def counts(xs):
        return dict(n=len(xs),outcome=dict(Counter(r['hits'][:2] for r in xs)))
    diagnostics[key]=dict(override=counts(events),changed=counts(changed),changed_at_first=sum(r['fork_new']=='1' for r in rows),
           tie=counts(eq),fewer_votes=counts([r for r in events if int(r['votes_free'])>int(r['votes_cap']) and r['fork_new']=='1']),
           step={k:counts([r for r in rows if r['fork_step']==k]) for k in '456'})
    if key=='test':
        for pair in ('01','10'):
            r=next(r for r in rows if r['hits'][:2]==pair and r['fork_step']=='4')
            examples.append({**{k:r[k] for k in ['seed','table','group','free','cap3','nleft','votes_free','votes_cap']},'result':pair,
                'evidence':assess_witness(r,'free' if pair=='10' else 'cap3')})
csvout('summary',summary);csvout('paired',paired)
extra=read('followup')
fup=[]
for k in ('test','transfer'):
    group=[r for r in extra if r['split']==k]
    for t in (4,5,6):
        for p in ('free','learn'+str(t)):
            fup.append({'group':k,**compare(group,p,'cap3',follow,t)})
csvout('followup_pairs',fup)
lessons=read('training')
diagnostics['training']={'states':len(lessons),'counterfactual_runs':2*len(lessons),'histories':sum(r['used']=='1' for r in lessons)}
diagnostics['optimism']=selection()
diagnostics['monotone']=sum(r['group']=='monotone' for r in raw)
diagnostics['examples']=examples
(D/'diagnostics.json').write_text(json.dumps(diagnostics,indent=2)+'\n')
for r in paired+fup:
    if r['group'] in ('test','transfer') and (r['a']=='free' or r in fup):
        print(r['group'],r['a'],r['budget'],r['hits_a'],r['hits_b'],r['n'],[round(r[k],4) for k in ('diff_pp','lo','hi')])
print(json.dumps(diagnostics,indent=1))

frows=read('foresight')
planpairs=[]
for k in ('test','transfer'):
    group=[r for r in frows if r['split']==k]
    for a,b in [('plan','plan_cap3'),('plan','cap3'),('plan','free'),('free','cap3'),('split_info','cap3'),('split_info','free')]:
        planpairs.append({'group':k,**compare(group,a,b,follow,6)})
csvout('foresight_pairs',planpairs)
posthoc=[]
for r in subsets['test']:
    if r['hits'][:2] not in ('10','01'): continue
    seq=r['cap3'].split('|'); k=int(r['fork_step'])
    c=seq[k-1];x=int(c[1:4]); b=int(c[-1]); y=int(seq[-1][1:4]); z=int(seq[-1][-1])
    pair=(b>z and x&y==x) or (z>b and x&y==y)
    posthoc.append(dict(seed=r['seed'],table=r['table'],outcome=r['hits'][:2],fork=k,
           votes_cap=int(r['votes_cap']),votes_free=int(r['votes_free']),forced_query=c,last=seq[-1],
           cap_success_step=len(seq) if r['hits'][1]=='1' else 0,forced_and_last_prove=int(pair)))
csvout('mechanism',posthoc)
print('witness check',Counter((r['outcome'],r['votes_cap']==0,r['forced_and_last_prove']) for r in posthoc))

interactions=[]
for k in ('test','transfer'):
    group=[r for r in frows if r['split']==k]
    data=defaultdict(lambda:[0,0])
    for r in group:
        x,y,u,v=[follow(r,p,6) for p in ['free','cap3','plan','plan_cap3']]
        data[r['seed']][0]+=(v-u)-(y-x)
        data[r['seed']][1]+=1
    lo,hi=ci(data)
    interactions.append(dict(group=k,n=len(group),cap_gain_two_minus_one=100*sum(d[0] for d in data.values())/len(group),lo=lo,hi=hi))
csvout('interaction',interactions)
