"""Integer checks, construction certificates and example. Python 3.10+."""
from pathlib import Path
from math import comb
import csv
import sys
import lift
import strips
import visible

if not __debug__:
    raise RuntimeError("Run without -O")
ROOT=Path(__file__).resolve().parent

def improved(b,m):
    if m%2:
        return min(lift.bound(b,m),m*improved(b,m-1)//(m-1))
    f={(41,40):1,(42,40):0}.get((b,m),2)
    k=m//2
    return min(lift.bound(b,m),(b*m+k*b-comb(k,2)+b+f)//3)

def arithmetic():
    assert lift.bound(41,4)==83 and lift.bound(41,10)==202
    assert 3*21+7*20>202 and 6*3<41
    assert lift.bound(42,8)==167<8*21
    assert comb(42-4*3,2)>37*9
    for b,m,g0,g in [(41,40,771,770),(42,40,791,790),(42,41,810,809)]:
        assert (lift.bound(b,m),improved(b,m))==(g0,g)
        print('b,m',b,m,'G upper',g0,'->',g,'length lower',1+2*b*m-g0,'->',1+2*b*m-g)
    def delta(k):
        i=(k-1).bit_length()
        d=2*k*(i-1)-2**(i+1)+2
        return k*(k-1)-4*k-8-3*d
    assert delta(21)==10
    for k in range(21,50001):
        assert delta(k+1)-delta(k)==2*k-4-6*(k.bit_length()-1)>0
    for b in range(41,100001):
        assert improved(b,b-1)<lift.bound(b,b-1)
    print('Checked m=b-1 for bases 41 through 100000 numerically.')

def bases():
    keys=set()
    extensions=0
    for m in range(11,41):
        c=2*strips.cut(m)+1
        for b in range(m+1+(m+1)%2,c+2*m,2):
            keys.add(f'{b},{m}')
            P=strips.family(b,m)
            n=b-1
            for r in range(10,m,2):
                j=r//2
                H,F=P[r][1:3]
                assert sorted(H+F)==list(range(n-2*j+2,n+1,2))
                assert set(F)=={n-2,n-2*j+2}
                assert all([d] in P[7] for d in H+F if d not in (n-2,n-4))
            for r in range(11,m,2):
                assert all([d] in P[6] for d in P[r][1] if d!=n-1)
            assert sorted(g[0] for row in P for g in row if len(g)==1 and 0 not in g)==list(range(1,b))
            D,R=lift.initial(b,m)
            if b>=c:
                assert all((r,min(g)) in R for r,row in enumerate(P) for g in row if lift.crossing(g,m))
                E,S=lift.lift(b,m,D,R)
                F=strips.family(b+2*m,m)
                lift.valid(b+2*m,lift.relabel(F,E),{(r,E[i]) for r,i in S})
                extensions+=1
    assert keys==set(lift.SEEDS) and len(keys)==1080
    assert extensions==sum(range(11,41))==765
    print('Verified 1080 starts and 765 lifts.')

def example():
    x,y=(ROOT/'example12x11.txt').read_text().split()
    assert len(x)==len(y)==205 and int(x,12)*11%12**205==int(y,12)
    w,z=[[int(d,12) for d in word[::-1]] for word in (x,y)]
    assert z==visible.output(12,11,w)
    G=visible.certify(12,11,w,z,False)
    assert G==sorted(tuple(sorted(g)) for row in strips.family(12,11) for g in row)
    assert len(G)==60 and visible.certify(12,11,w,z)==1
    print('12 x11, 205-digit witness, 60 groups, unique modulo state names.')
    for b,m in [(12,11),(14,12),(16,15),(40,39),(41,40),(42,40),(120,17)]:
        P,C=lift.generate(b,m)
        w=lift.make(b,P,C)
        z=visible.output(b,m,w)
        assert visible.certify(b,m,w,z,False)==sorted(tuple(sorted(g)) for row in P for g in row)
    print('Seven further Euler tours checked against reconstructed partitions.')

def table(write=False):
    data=[['base','multiplier','v15_lower','new_lower','v15_upper','new_upper']]
    for b in range(11,101):
        for m in range(9,min(40,b-1)+1):
            u=1+2*b*m-strips.groups(b,m)
            v=u+((m-9)//2 if b%2==0 else 0)
            a=lift.relation(b,m)
            l=1+2*b*m-improved(b,m)
            assert a<=l<=u<=v
            data.append([b,m,a,l,v,u])
    path=ROOT/'bounds.csv'
    if write:
        with path.open('w',newline='') as f:csv.writer(f).writerows(data)
    with path.open() as f:assert list(csv.reader(f))==[list(map(str,r)) for r in data]
    print(len(data)-1,'table rows verified.')

if __name__=='__main__':
    arithmetic()
    example()
    bases()
    table('--write' in sys.argv)
