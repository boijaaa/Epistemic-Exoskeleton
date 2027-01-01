"""Direct Rule73 verification, then a clock circuit and collision table.
Usage: python3 returning.py  (standard library only).
"""
from itertools import product
def P(n):
    return '10'+'220'*(n-1)+'1'
def step(x):
    return ''.join(('2' if (l=='0')!=(r=='0') else '1') if c=='0' else str(int(c)-1) for l,c,r in zip(x,x[1:],x[2:]))
def project(t):
    # Radius-one automaton on [-T,T], bit x+T stores cell x.
    T=t+4
    s=1<<T
    mask=(1<<(2*T+1))-1
    for j in range(t+1):
        if j==t:a=s
        l=s<<1|j%2;r=s>>1|((j%2)<<(2*T))
        s=(~(l|s|r)|(s&(l^r)))&mask
    return ''.join('0' if not (a>>i)&1 else '2' if (s>>i)&1 else '1' for i in range(T,T+t+1,2))
def k(l,c,r):
    return (l==c)==(c==r)
def h(l,c,r):
    return k(l,c,r) and c=='0'
def flip(u,v,a,b):
    return (a!=b) and (v if a else u)!='1'
for w in product('012',repeat=5):
    a,b,c,d,e=w
    l,m,r=h(a,b,c),h(b,c,d),h(c,d,e)
    assert k(*step(w))==k(b,c,d)^flip(b,c,l,m)^flip(c,d,m,r)
print('K and H local rule: passed all 243 contexts')
for t,i in [(1251,344),(1888,498),(2427,673),(2462,340),(2838,489)]:
    a=project(t)[i-11:i+11]
    assert a[8:14]==P(2)
    x=a
    for _ in range(5):x=step(x)
    assert x==project(t+5)[i-6:i+6]==P(4)
    assert project(t+7)[i-5:i+5]=='0'*10
    print(t,i,a,'->',x)
for t,i in [(524,83),(987,245)]:
    n=3 if t==524 else 5
    q=3*n//2
    a=project(t)[i-q:i+q+1]
    assert a==P(n) and project(t+2)[i-q+1:i+q]=='0'*(3*n-2)
    print(t,i,a,'active at +2',3*n-4)
for n in range(3,100):
    s=P(n)
    for a,b in product('012',repeat=2):
        x=a*5+s+b*5
        for _ in range(5):x=step(x)
        assert x[2:-2]=='2'+'1'*(3*n-6)+'2', (n,x)
print('No centered five-step repeat from P3 onward (finite checks 3..99)')
