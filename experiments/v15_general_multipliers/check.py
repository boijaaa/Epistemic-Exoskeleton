"""Full finite certificate checks and independent experiments. Run python check.py."""
from pathlib import Path
import csv,sys
from collections import defaultdict
from universal import build,ub,show,universal
from lift import SEEDS,initial,valid,make,bound,relation,lift,cut,groups,family,relabel
from visible import certify,output
from minflow import fixed,exact

ROOT=Path(__file__).resolve().parent
def flow_check(b,P,w):
    m=len(P)
    blocks=[(r,g)for r,row in enumerate(P) for g in row]
    idx={(r,p):i for i,(r,g)in enumerate(blocks)for p in g}
    r=0;H=set();f={}
    for p,y in zip(w,w[1:]):
        q=(m*p+r)//b
        v=idx[q,y]
        assert f.setdefault((r,p),v)==v
        H.add((idx[r,p],v));r=q
    assert fixed(b,P,H)==len(w)-b*m-1

def test_word(b,m,P,R,full=False):
    w=make(b,P,R)
    y=output(b,m,w)
    def num(x):
        a=0
        for i in reversed(x):a=a*b+i
        return a
    assert num(y)==m*num(w)%(b**len(w))
    assert certify(b,m,w,y,False)==sorted(tuple(sorted(g))for row in P for g in row)
    assert len(w)>=relation(b,m)
    if full:
        flow_check(b,P,w)
        assert certify(b,m,w,y)==1
    return w,y

def check_seeds(limit):
    cases=steps=0
    for m in range(9,limit+1):
        c=2*cut(m)+1
        for b in range(m+1,c+2*m):
            assert f'{b},{m}' in SEEDS
            D,R=initial(b,m)
            P=family(b,m)
            assert sum(map(len,P))==groups(b,m)<=bound(b,m)
            if b>=c:
                E,S=lift(b,m,D,R)
                assert sorted(E)==list(range(b+2*m))
                valid(b+2*m,relabel(family(b+2*m,m),E),{(r,E[i])for r,i in S})
                steps+=1
            cases+=1
    print('Verified seeds',cases,'residue classes',steps,flush=True)

def write_or_check(name,A):
    if '--write' in sys.argv:
        with (ROOT/name).open('w',newline='')as f:csv.writer(f,lineterminator='\n').writerows(A)
    else:
        with (ROOT/name).open()as f:assert list(csv.reader(f))==[list(map(str,r))for r in A]

def run():
    from multi import tests
    tests()
    for (b,m),L in [((3,2),9),((4,2),12),((4,3),18),((5,3),22)]:
        assert exact(b,m)==L
    print('Small exact-flow tests OK',flush=True)
    check_seeds(10 if '--quick' in sys.argv else 40)
    A=[['base','m','parity_lower','constructed','gap','independent_namings','input','output']]
    for m in range(9,13):
        for b in range(m+1,21):
            P,R,method=build(b,m)
            direct=m<=10 and b<=13
            w,y=test_word(b,m,P,R,direct)
            lower=relation(b,m)
            if m==9: assert len(w)==lower==(27*b)//2+3
            if m==10:assert len(w)==15*b+4+(b%2==0)
            A.append([b,m,lower,len(w),len(w)-lower,1 if direct else '',show(w,b),show(y,b)])
    write_or_check('examples.csv',A)
    print('Examples OK',len(A)-1,'independent counts',sum(r[5]==1 for r in A),flush=True)
    B=[['m','odd_base_gap','even_base_gap']]
    for m in range(9,41):
        B.append([m,*[bound(b,m)-groups(b,m) for b in (101,100)]])
    write_or_check('gaps.csv',B)
    for m,b in [(9,257),(10,256),(11,257),(12,200),(20,187),(40,251)]:
        P,R,_=build(b,m)
        w,y=test_word(b,m,P,R)
        assert len(w)==1+2*b*m-groups(b,m)
    for m in list(range(2,41))+[41,53,100]:
        for b in [m+1,3*m,4*m-1,6*m+3]:
            P,R=universal(b,m)
            assert sum(map(len,P))==1+2*b*m-ub(b,m)
            if m<=10 or (m>=41 and b==3*m):test_word(b,m,P,R)
    print('Universal construction tests OK. PASS')

if __name__=='__main__':run()
