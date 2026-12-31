"""Post hoc anonymous relation search. The formula is not in the policy or candidate list.
Only the evaluator sees the response, the learner receives one bit per decision."""
import itertools as it, sys, random, json, math
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P/'lab'))
import search
# Six anonymous coordinates for each of three shifts, with one nuisance pole outside S.
def panel(seed,N,primes,field):
    rng=random.Random(seed)
    for _ in range(N):
        p,r=rng.sample(primes,2)
        A=rng.choice((6,12,18))
        q=p**A
        c=r**rng.randint(1,5)
        R=q*c
        while True:
            a=rng.randrange(-3*R,4*R); b=rng.randint(1,2*R)
            if math.gcd(a*a+field*b*b,R)==1:break
        x=rng.randrange(12)
        vals=[]
        for n in (x,x+1,x+2):
            numerator=(a-R*n)**2+field*b*b
            ea=Q(R*R,numerator)
            ef=Q(numerator,c*c)
            assert ea*ef==q*q
            vals.extend([ea,ef])
        yield [vals[i] for i in perm],q*q

# Exhaustive primitive rational linear forms. Reject on the first failing training example.
def discover(samples):
    count=0; certified=[]
    for coef in it.product(range(-3,4),repeat=6):
        if not (0<sum(bool(c) for c in coef)<=3):continue
        for den in range(1,5):
            if math.gcd(*coef,den)!=1:continue
            count+=1
            if all(check(coef,den,x,y) for x,y in samples):
                certified.append((coef,den))
    return dict(tried=count,valid=certified)
def check(coef,den,x,y):
    return sum(c*v for c,v in zip(coef,x) if c)==den*y
def quality(A,models):
    return np.asarray([int(any(all(active or not c for active,c in zip(m,coef)) for coef,den in models)) for m in A])
def fit(A,valid):
    val=quality(A,valid)
    trainT,raw,info,cols=search.history(A,307,n=32)
    assert cols==list(range(6))
    def reward(k,u):return val[k]
    return [(seed,col,search.stages(trainT,raw,reward,seed,col))
            for seed in (117,118,119) for col in [0,1,2]]
def evaluate(A,models,valid):
    T,raw,info,_=search.history(A,308,n=32)
    val=quality(A,valid)
    def reward(k,u):return val[k]
    runs=[]
    for seed,col,model in models:
        ans,*_=search.evaluate(model,T,raw,reward,seed,col,n=50000)
        runs.append(dict(seed=seed,mode=col,**{k:v for k,v in ans.items() if not k.endswith('_seen')}))
    means={col:{k:sum(row[k] for row in runs if row['mode']==col)/150000
         for k in ('learned','silent','random','shuffle','smallest_est')} for col in (0,1,2)}
    return dict(new_history=info,success_masks=int(val.sum()),runs=runs,means=means)
perm=random.Random(8701).sample(range(6),6)
train=list(panel(314,120,[7,11,19,23],1))
res=discover(train)
rotated=discover([(x,y) for (x,_),(_,y) in zip(train,train[1:]+train[:1])])
A=np.array(list(it.product((0,1),repeat=6))[1:],dtype=np.int8)
models=fit(A,res['valid'])
test=list(panel(315,4096,[31,43,47,59,67,71],2))
survived=[(c,d) for c,d in res['valid'] if all(check(c,d,x,y) for x,y in test)]
assert survived==res['valid'] and len(survived)==1 and not rotated['valid']
report=evaluate(A,models,survived)
coef,den=survived[0]
checks={'upper':0,'exact':0,'positive_only':0,'all_abs':0}
for x,y in test:
    upper=sum(max(c,0)*v for c,v in zip(coef,x))/den
    allabs=sum(abs(c)*v for c,v in zip(coef,x))/den
    assert Q(y)<=upper<=allabs
    checks['upper']+=int(y<=upper)
    checks['exact']+=int(upper==y)
    checks['positive_only']+=int(upper<=2*y)
    checks['all_abs']+=int(allabs<=2*y)
out=dict(seed=8701,columns=[('A' if j%2==0 else 'F')+str(j//2) for j in perm],
         train=len(train),test=len(test),result=res,rotated=rotated,verified=survived,checks=checks,**report)
print({k:v for k,v in out.items() if k not in ('runs','new_history')})
(P/'anonymous.json').write_text(json.dumps(out,indent=2)+'\n')

# Post hoc size baselines, including a setting where cardinality is uninformative.
from math import comb
size_counts=[int((A.sum(1)==i).sum()) for i in range(7)]
success_size=[int(quality(A[A.sum(1)==i],res['valid']).sum()) for i in range(7)]
cum=0
best_size=Q(0)
for count,good in zip(size_counts[1:],success_size[1:]):
    best_size+=Q((cum+count)**5-cum**5,len(A)**5)*Q(good,count)
    cum+=count
equal=A[A.sum(1)==3]
control=evaluate(equal,fit(equal,res['valid']),survived)
out['size_only']=float(best_size)
out['same_size']=control
print('max-size',float(best_size),'same-size',control['means'])
(P/'anonymous.json').write_text(json.dumps(out,indent=2)+'\n')
