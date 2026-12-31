"""Semistable Weierstrass family over Q(i). Exact Gaussian arithmetic and cutoffs.
Each N is the absolute field norm. No LANA initial data are asserted."""
from fractions import Fraction as R
from pathlib import Path
import itertools,json,collections,math
def multiply(z,t):
    a,b=z;c,d=t
    return a*c-b*d,a*d+b*c
def norm(z):return z[0]**2+z[1]**2
def weights(T):
    return [math.prod(i-j for j in T if i!=j) for i in T]
rows=[]; stats=collections.Counter()
for p,A,u,v in itertools.product([7,11,19,23],[6,12,18,24,36],range(1,7),range(1,6)):
    assert p%4==3 and A%6==0 and A%5
    Q=p**A
    t=(u*Q,v*Q)
    b=multiply(t,(-1-432*t[0],-432*t[1])) # discriminant = b, J=1/b
    N=norm(b)
    assert N and N%(Q*Q)==0 and (N//(Q*Q))%p!=0
    # S consists of the inert prime over p. The other finite poles have norm M.
    M=N//(Q*Q)
    def observe(n):
        a=(1-n*b[0],-n*b[1])
        # a+n*b=1 as Gaussian integers, so no ideal cancellation.
        assert (a[0]+n*b[0],a[1]+n*b[1])==(1,0)
        Fp=norm(a)
        F=R(Fp,M); I=R(N,Fp)
        assert F*I==Q*Q
        assert Fp*max(I,1)==max(N,Fp)
        return Fp,F,I
    record=dict(p=p,A=A,u=u,v=v,outside_norm=str(M),selected_norm=str(Q*Q),grids=[])
    for T in [(0,1,2),(0,48,96),(0,1,96),(1,2,96)]:
        vals=[observe(n) for n in T]
        d=weights(T)
        assert sum(a[1]/j for a,j in zip(vals,d))==Q*Q
        half=sum(a[1]/j for a,j in zip(vals,d) if j>0)
        both=sum(a[1]/abs(j) for a,j in zip(vals,d))
        pos=sum(R(a[0],j) for a,j in zip(vals,d) if j>0)
        assert Q*Q<=half<=both and pos==M*half
        # Ratio 2 is a diagnostic tolerance on the exponential scale, not the IUT budget.
        for key,z in [('absolute',both),('drop',half),('positive_only',pos)]:
            stats[str(T)+' '+key]+=int(z<=2*Q*Q)
        record['grids'].append(dict(T=T,relative_upper=str(half/(Q*Q)),both=str(both/(Q*Q))))
    rows.append(record)
out=dict(curves=len(rows),within_factor_two=stats,rows=rows)
print(len(rows),stats)
Path('curves.json').write_text(json.dumps(out,indent=1)+'\n')
