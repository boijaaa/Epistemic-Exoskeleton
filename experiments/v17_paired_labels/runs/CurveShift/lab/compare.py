"""Reproduce v0.16, apply necessary arithmetic tests and compute the post hoc controls."""
from collections import Counter
from decimal import Decimal as D, getcontext
from pathlib import Path
from fractions import Fraction
import json,math,itertools
from budget import compute
P=Path(__file__).resolve().parents[1]
def get(file):return json.loads((P/file).read_text())
data=get('data/test.json')
truth=get('data/test_hidden.json')
orig=get('data/budget.json')['records']
assert compute(40)==compute(70)==orig
frozen=get('logs/reserve_eval.json')
fresh=get('data/reserve.json')
conf=Counter(str(r['y'])+str(yp) for pair,out in zip(fresh,frozen['pairs'],strict=True)
             for r,yp in zip(pair,out['predictions'],strict=True))
recover=Counter()
for j, (i,order,maps) in enumerate(get('data/reserve_index.json')['pairs']):
    for a,(u,positions) in enumerate(zip(order,maps)):
        stat=frozen['pairs'][j]['states'][a]
        l=truth[i][0][0]
        recover['level']+=stat['ell']==l
        for val,z in zip(stat['N'],sorted(positions,key=lambda z:int(data[i]['x'][z][1])),strict=True):
            e=int(data[i]['x'][z][4])
            recover['orders']+=Fraction(val)==truth[i][z][1]+2*l*e*u
            recover['rows']+=1
def upward(a,l):
    t=6*((a+5)//6)
    return t if t%l else t+6
def records(precision):
    getcontext().prec=precision
    pi=D('3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628')
    tabs=[];checks=Counter();thresh=Counter()
    for rec in orig:
        i=rec['id']; info=truth[i];n=(info[0][0]-1)//2;l=2*n+1;s=D(n+1)*l/6
        rows=[(int(p),int(e),a,r) for (_,p,_,_,e),(_,a,r) in zip(data[i]['x'],info)]
        for tag,do in (('all',True),('old_pass',bool(rec['passes'][-1]))):
            if not do:continue
            for what,fn in [('original',lambda a,e:a%6==0),('shifted',lambda a,e:(a+2*l*e)%6==0),('step1',lambda a,e:e%3==0)]:
                xs=[fn(a,e) for p,e,a,r in rows]
                checks[tag+'_'+what+'_rows']+=sum(xs)
                checks[tag+'_'+what+'_tables']+=all(xs)
            checks[tag+'_total_rows']+=len(rows)
        weights=[D(p).ln() for p,e,a,r in rows];W=sum(weights)
        B=D(n+3)*(W/5+D(2).ln()/4+pi.ln()/2)
        def check(values):
            H=Q=D(0)
            for b,weight,(p,e,a,r) in zip(values,weights,rows,strict=True):
                assert b>0 and b%l and r*e<=p-2 and r*b%(2*l)==0
                den=2*l*e
                Q+=weight*b/den
                H+=weight*sum((j*j*b)%den for j in range(1,n+1))/(den*n)
            return B+H-(s-1)*Q
        a=[v[2] for v in rows]
        margin=check(a)
        assert str(round(margin,12))==rec['margin'][2]
        assert (margin>0)==bool(rec['passes'][-1])
        def shifted(v,k):
            return [b+2*l*e*delta for b,delta,(_,e,_,_) in zip(v,k,rows)]
        size=len(rows)
        assert (check(shifted(a,[1]*size))>0)==bool(rec['shifted'])
        base=[upward(b,l) for b in a]
        small=[1 if e%3==0 else 3 for _,e,_,_ in rows]
        variants=[base,shifted(base,small),shifted(base,[3]*size)]
        assert all(b%6==0 for xs in variants for b in xs)
        verdicts=[check(xs) for xs in variants]
        assert min(map(abs,verdicts))>D('1e-25')
        loss=[(s-1)*v for v in weights]
        if margin>0:
            thresh['old_pass']+=1
            for mask in itertools.product((0,1),repeat=size):
                if not any(mask):continue
                m=margin-sum(t*v for t,v in zip(mask,loss))
                thresh['subsets']+=1;thresh['failures']+=int(m<0)
        tabs.append(dict(id=i,corrected=base,steps=small,passes=[int(v>0) for v in verdicts],
                         margins=[str(round(v,10)) for v in verdicts]))
    return dict(sieve=checks,subsets=thresh,counts=list(map(sum,zip(*(a['passes'] for a in tabs)))),
        held=conf,recovery=recover,tables=tabs)
res=records(40)
assert res==records(70)
print({k:v for k,v in res.items() if k!='tables'})
(P/'logs/comparison.json').write_text(json.dumps(res,indent=2)+'\n')
