"""Post hoc tests for reaching a multiple of 6, keeping ℓ and e fixed."""
from pathlib import Path
from fractions import Fraction
import json
from math import gcd
base=Path(__file__).resolve().parents[1]
def read(p):return json.loads((base/p).read_text())
d=read('data/test.json')
truth=read('data/test_hidden.json')
b=read('data/budget.json')['records']
result=[]
for rec in b:
    i=rec['id']
    probes=[]
    for (_,p,g,j,e),(l,a,r) in zip(d[i]['x'],truth[i],strict=True):
        e,j=int(e),int(j)
        shift=2*l*e
        assert l%3
        can=a%2==0 and (e%3!=0 or a%3==0)
        k=next((k for k in range(3) if (a+k*shift)%6==0),None)
        assert can==(k is not None)==(a%gcd(6,shift)==0)
        if k is not None:
            t=a+k*shift
            assert gcd(t,l)==1 and r*t%(2*l)==0 and (j*j*t) % shift==(j*j*a) % shift
        # The relaxed problem keeps only a single fractional observation g_j.
        stride=shift//gcd(j*j,shift)
        u=next((u for u in range(6) if (a+u*stride)%6==0),None)
        assert (u is not None)==(a%gcd(6,stride)==0)
        if u is not None:
            assert Fraction(j*j*(a+u*stride),shift)%1==Fraction(g)
        probes.append([a%2==0,k,u])
    result.append(dict(id=i,passed=bool(rec['passes'][-1]),rows=probes))
counts={}
for tag,selected in [('all',result),('old_pass',[x for x in result if x['passed']])]:
    counts[tag]={}
    for name,fn in [('even',lambda t:t[0]),('full_shift',lambda t:t[1] is not None),
                    ('one_j',lambda t:t[2] is not None)]:
        ids=[x['id'] for x in selected if all(fn(t) for t in x['rows'])]
        counts[tag][name]=dict(rows=sum(fn(t) for x in selected for t in x['rows']),tables=len(ids),ids=ids)
print(counts)
(base/'logs/repair.json').write_text(json.dumps(dict(counts=counts,details=result),indent=1)+'\n')
