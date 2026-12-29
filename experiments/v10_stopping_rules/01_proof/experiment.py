"""Offline experiment. Python 3.10+. Run with python experiment.py."""
from __future__ import annotations
import csv
import hashlib
import json
from pathlib import Path
from random import Random
from statistics import median
from collections import Counter
from math import comb, factorial

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'results'
def require(ok, msg):
    if not ok:
        raise AssertionError(msg)

for name, blob in [('bits','b44d924fa2b9d21e52e8730fae69e8f47eb537ef'),
                   ('engine','a04923d91c8c485ad1402034a351006066af7ff3'),
                   ('mono','6e0297a5bb1a448f83c57d535a28bead9385909a')]:
    raw=(ROOT/'upstream'/(name+'.py')).read_bytes()
    require(hashlib.sha1(b'blob %d\0'%len(raw)+raw).hexdigest()==blob, name+' source differs')
from upstream import bits as ak, engine as ee, mono

Q = range(256)
AXES = [n for n in Q if n%16==0 or n//16==0]
POOL = [n for n in Q if n not in AXES]
ak.Q=Q  # adapt the question domain. M is installed for each candidate index.
def features(axis):
    # axis keys only. Bit 0 and 1 indicate the two negative signs.
    return [axis[n%16]+2*axis[n//16*16]+4*(n%8)+32*((n//16)%8) for n in Q]

def infer(ask, policy, allow=True, delay=0, seed=0):
    seen={n:ask(n) for n in AXES}
    x=features(seen)
    require(len(set(x))==256,'need a bijection for this experiment')
    order=POOL.copy()
    if policy=='random': Random(seed).shuffle(order)
    history=[]
    table=''
    def reset(t):
        index=ee.search(t)
        ak.M=[index.mask[r] for r in x]
        possible=index.consistent([x[n] for n in seen],list(seen.values()))
        return index,possible
    idx,s=reset(table)
    initial=s.bit_count()
    count=0
    while True:
        if not s:
            if table or not allow: break
            *_,log=ee.failures([x[n] for n in seen],list(seen.values()))
            status,table=ee.induce(tuple(sorted(log)))
            if status!='induced': break
            idx,s=reset(table)
            history[-1].update(induced=table,refit=s.bit_count())
            continue
        need_probe=(not table and policy in ('audit','hybrid') and count>=delay)
        if s.bit_count()==1 and not need_probe: break
        if need_probe:
            obs={x[n]:v for n,v in seen.items()}
            scores={n:mono.score(x[n],obs) for n in POOL if n not in seen}
            q=max(scores,key=scores.get)
            rule='score'
        elif policy in ('active','hybrid'):
            q=ak.choose(s,count%2,(True,True),seen)
            rule='choose'
        else:
            q=next(n for n in order if n not in seen)
            rule='ascending' if policy!='random' else 'random'
        v=ask(q)
        seen[q]=v
        before=s.bit_count()
        votes=(s & ak.M[q]).bit_count()
        s=ak.keep(s,q,v)
        count+=1
        event=dict(rule=rule,n=q,row=x[q],negative=v,before=before,votes_negative=votes,left=s.bit_count())
        if rule=='score':
            event.update(score=scores[q],ties=sum(z==scores[q] for z in scores.values()))
        history.append(event)
    item=idx.items[s.bit_length()-1] if s.bit_count()==1 else None
    return dict(initial=initial,extra=count,history=history,table=table,
                expression=item[1] if item else None), item, x

def evaluate(c,policy,allow=True,delay=0,seed=0):
    record,item,x=infer(lambda n: int(c[n]<0),policy,allow,delay,seed)
    if item is None:
        record.update(errors=None,verified=False)
        return record,None
    # Full coefficient check is external to the query policy.
    column=item[0]
    pred=[1-2*((column>>a)&1) for a in x]
    errors=[i for i in Q if pred[i]!=c[i]]
    record.update(errors=len(errors),verified=not errors)
    return record,column

def census(c):
    y={n:int(c[n]<0) for n in AXES}
    x=features(y)
    idx=ee.search('')
    s=idx.consistent([x[n] for n in AXES],list(y.values()))
    result=Counter()
    for n in POOL:
        votes=(idx.mask[x[n]]&s).bit_count()
        key='split' if 0<votes<s.bit_count() else ('agree_wrong' if bool(votes)!=(c[n]<0) else 'agree_right')
        result[key]+=1
        require((key=='agree_wrong')==(x[n]%4==3),'unexpected blind spot')
    return dict(result)

def product(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b): z[i+j]+=v*w
    return z

def translate(column,c):
    # Extract 2-by-2 sign rule. Reject any dependence on the other six features.
    rule=[]
    for pair in range(4):
        values={1-2*((column>>r)&1) for r in range(pair,256,4)}
        require(len(values)==1,'depends on nuisance bits')
        rule.append(values.pop())
    require(rule[0]==1 and rule[0]*rule[3]==rule[1]*rule[2] and rule[1]==rule[2]==-1,
            'not the signed multiplication rule')
    checks=[]
    def split(z,stride):
        if len(z)==2:
            require(z[0]==1,'non-unit constant')
            return [(stride,z[1])]
        d=next(k for k in range(2,len(z)) if k*k==len(z))
        a,b=z[:d],z[::d]
        rebuilt=[rule[int(u<0)+2*int(v<0)] for v in b for u in a]
        require(rebuilt==z,'block test')
        checks.append([len(z),stride,d])
        return split(a,stride)+split(b,stride*d)
    factors=split(c,1)
    expanded=[1]
    for k,sign in factors:
        expanded=product(expanded,[1]+[0]*(k-1)+[sign])
    require(expanded==c,'integer polynomial expansion')
    order=sum(v==-1 for _,v in factors)
    moments=[]
    for k in range(order+1):
        a,b=[sum(n**k for n,v in enumerate(c) if v==sig) for sig in (1,-1)]
        moments.append([k,a,b,a-b])
    lead=factorial(order)
    for k,sign in factors: lead*=(-k if sign==-1 else 2)
    require([v[-1] for v in moments]==[0]*order+[lead],'moment check')
    return dict(rule=rule,blocks=checks,factors=factors,exact=True,moments=moments)

def exhaustive():
    # All sign strings of length 16 with first sign +1, independent of the target.
    dist=Counter()
    examples={}
    for m in range(1<<15):
        z=[1]+[1-2*((m>>j)&1) for j in range(15)]
        k=next(k for k in range(16) if sum(a*comb(n,k) for n,a in enumerate(z)))
        dist[k]+=1
        examples[k]=z
    best=max(dist)
    return dict(counts=dict(sorted(dist.items())),maximum=best,winners=dist[best],example=examples[best],
                max_product=2*best,ordered_pairs_at_max=dist[best]**2)

def main():
    OUT.mkdir(exist_ok=True)
    raw=''.join((ROOT/'polynomial.txt').read_text().split())
    require(len(raw)==256 and set(raw)=={'+','-'},'input')
    c=[1 if t=='+' else -1 for t in raw]
    tests={}
    for name,policy,allow in [('ascending','fixed',True),('balance','active',True),
                              ('audit_frozen','hybrid',False),('audit_ascending','audit',True),
                              ('audit_balance','hybrid',True)]:
        tests[name],col=evaluate(c,policy,allow)
    require(tests['audit_balance']['verified'],'candidate did not verify')
    proof=translate(col,c)
    delays=[evaluate(c,'hybrid',delay=d)[0] for d in range(7)]
    rand=[evaluate(c,'random',seed=i)[0] for i in range(500)]
    nums=[t['extra'] for t in rand if t['verified']]
    summary=dict(trials=len(rand),verified=len(nums),median_extra_if_verified=median(nums),
                 failed=sum(not r['verified'] for r in rand))
    corrupted=c.copy()
    corrupted[255]*=-1
    control,other=evaluate(corrupted,'hybrid')
    require(other==col and control['errors']==1,'mutation check')
    optimum=exhaustive()
    z=optimum['example']
    require([a*b for b in z for a in z]==c,'independent optimum different')
    data=dict(census=census(c),tests=tests,delays=delays,random=summary,mutated_255=control,
              proof=proof,enumeration=optimum)
    (OUT/'record.json').write_text(json.dumps(data,indent=2)+'\n')
    def write(name,header,rows):
        with (OUT/name).open('w',newline='') as f:
            w=csv.writer(f);w.writerow(header);w.writerows(rows)
    write('random.csv',['seed','questions','errors','verified'],[(i,r['extra'],r['errors'],r['verified']) for i,r in enumerate(rand)])
    write('groups.csv',['plus','minus'],zip(*[[n for n in Q if c[n]==sig] for sig in (1,-1)],strict=True))
    write('powers.csv',['k','plus','minus','difference'],proof['moments'])
    print(data['census'])
    for name,r in tests.items(): print(name,r['extra'],r['errors'],r['expression'])
    for d,r in enumerate(delays):print(d,r['extra'],r['errors'],r['history'][d])
    print(summary,proof,optimum)
if __name__=='__main__': main()
