"""Three-step precursor B=100000; at six steps only two phases survive.
Clock columns at t-7 are read left to right from the origin; no data files needed.
"""
from itertools import product
def tick(a,b,c):return str(1+((a=='0')^(c=='0')) if b=='0' else int(b)-1)
def F(a,b,c):return str(0 if b=='2' else int(b)+((a==b)^(c==b)))
def four(w):
    return F(*(F(*w[i:i+3])for i in range(3)))
def prove():
    patterns=('010001','001010')
    Q=set()
    for a,b in product('012',repeat=2):
        w=b+a+'1'+a+b
        assert four(w)=='1' and tick(*w[1:4])=='0'
        Q.add((w[1:],3))
    seen={}; i=1
    while (i%6,frozenset(Q)) not in seen:
        seen[(i%6,frozenset(Q))]=i
        Z=set()
        for h,p in Q:
            for x in '012':
                w=h+x
                if four(w)!='100'[i%3]:continue
                y=tick(*w[1:4])
                b=p&sum(1<<j for j,M in enumerate(patterns) if M[i%6]==y)
                Z.add((w[1:],b))
        Q=Z
        if (i+1)%3==0:assert {b for _,b in Q}=={1,2}
        print('columns',i+1,'states',len(Q),'candidate masks',sorted({p for _,p in Q}))
        i+=1
    print('Before column',i,'same state set as before',seen[(i%6,frozenset(Q))])
if __name__=='__main__':prove()
