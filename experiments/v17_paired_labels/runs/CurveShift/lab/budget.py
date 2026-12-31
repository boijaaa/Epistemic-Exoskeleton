"""Post hoc controls on scalar tables, never claimed to represent global curves."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from math import gcd
import json
root=Path(__file__).resolve().parents[1]
read=lambda name: json.loads((root/name).read_text())
def compute(prec):
    getcontext().prec=prec
    data=read('data/test.json')
    truth=read('data/test_hidden.json')
    blocks=read('logs/rigid.json')['blocks']
    pi=D('3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628')
    results=[]
    for idx,(rec,info) in enumerate(zip(data,truth,strict=True)):
        if not rec['y']: continue
        l=info[0][0]; n=(l-1)//2
        s=D(n+1)*l/6
        W=Q=G=H=D(0);extra=[]
        for row,(level,a,r) in zip(rec['x'],info,strict=True):
            m,p,g,j,e=row
            m,p,j,e=map(int,(m,p,j,e)); g=F(g)
            den=2*l*e
            assert l==level==(2*e*g).denominator
            assert g+m==F(j*j*a,den) and 0<=g<1 and p-2>=r*e
            log=D(p).ln()
            W+=log
            Q+=D(a)*log/den
            rem=[i*i*a%den for i in range(1,n+1)]
            assert r*(a+den)%(2*l)==0 and gcd(a+den,l)==1
            assert rem==[i*i*(a+den)%den for i in range(1,n+1)]
            old=D(n+1)*log/(2*den)
            new=D(sum(rem))*log/(n*den)
            assert new>=old-D('1E-24')
            G+=old;H+=new;extra.append(new-old)
        V0=D(n+3)*W/5
        V=V0+D(n+3)*D(2).ln()/4+D(n+3)*pi.ln()/2
        costs=(s-1)*Q
        targets=[V0+G,V+G,V+H]
        covered=set()
        scores=[V+G]
        for b in blocks:
            covered.update(i-1 for i in b if i<=len(extra))
            scores.append(V+G+sum(extra[i] for i in sorted(covered)))
        assert abs(scores[-1]-targets[-1])<D('1e-23')
        vals=targets+scores
        assert min(abs(x-costs) for x in vals)>D('1e-20')
        assert abs(V+H-(s-1)*(Q+W))>D('1e-20')
        results.append(dict(id=idx,passes=[int(x>=costs) for x in targets],
            first=next((i for i,v in enumerate(scores) if v>=costs),-1),
            shifted=int(V+H>=(s-1)*(Q+W)),margin=[str(round(x-costs,12)) for x in targets]))
    return results
def control():
    rows=read('data/test.json');truth=read('data/test_hidden.json')
    counts=Counter()
    for rec,t in zip(rows,truth,strict=True):
        if not rec['y']:continue
        l,a,r=t[0];e=int(rec['x'][0][4])
        for delta in [0,2*l*e]:
            def meas(j,b):
                q=F(j*j*b,2*l*e)
                return q,int(q),q-int(q)
            q,m,g=meas(1,a);Q,M,G=meas(2,a+delta)
            assert G==meas(2,a)[2] and (2*e*g).denominator==(2*e*G).denominator==l
            assert (4*q==Q)==(delta==0)
            counts['same_denominator_pass']+=1
            counts['rate_inconsistent' if delta else 'rate_consistent']+=1
    return dict(counts)
if __name__=='__main__':
    results=compute(40)
    assert results==compute(70)
    out=dict(same_site_control=control(),total=len(results),sufficient_counts=list(map(sum,zip(*(x['passes'] for x in results)))),
       earliest=sorted(Counter(x['first'] for x in results).items()),shifted_sum=sum(x['shifted'] for x in results))
    print(out)
    (root/'logs/budget.json').write_text(json.dumps(dict(summary=out,records=results),indent=2)+'\n')
