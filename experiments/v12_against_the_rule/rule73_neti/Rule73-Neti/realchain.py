from peel import *
from tri import D
def check(w,n):
    # Clock antecedents of a reflected even row, using 2n ticks.
    Z=set()
    for a in product('012',repeat=n):
        p=''.join(a);s=p[::-1]+'1'+p
        if fold(s)==w[0]:Z.add(s[1:])
    for i,v in enumerate(w[1:],1):
        Z={(z+b)[1:]for z in Z for b in '012'if fold(z+b)==v}
        if not Z:return i+1
    return None
def encode(p):return ''.join(D[a+b] for a,b in zip(p,p[1:]))
def advance(s):
    return ''.join(F(a+b+c)for a,b,c in zip(s[1]+s,s,s[1:]))
def validate():
 for p,stop in [('10121',12),('20121',16),('0121',None)]:
    assert check(encode(p),3)==stop
    print('path',p,encode(p),'first impossible length',stop)
 cand=[]
 for a in product('012',repeat=5):
    p=''.join(a)
    if any(x==y for x,y in zip(p,p[1:])):continue
    s=encode(p)+'120002'
    if advance(advance(advance(s)))=='100'*8+'101' and check(s,3) is None:
        cand.append(p);print('surviving',p,s)
 assert cand==['12021','12101','12121']
if __name__=='__main__':
 from line import C,X
 for t,p,k in [(12657,'1',1),(28501,'21',7),(384861,'121',13),(1170837,'0121',19)]:
    s=encode(p)+'120002'
    assert C(t-9).startswith(s)
    u=s
    for _ in range(3):u=''.join(F(a+b+c)for a,b,c in zip(u[1]+u,u,u[1:]))
    assert u=='100'*(len(p)*2-2)+'101'
    assert C(t-3).startswith('100'*(len(p)*2-2)+'101')
    assert X(t-1).startswith('10'*k+'00')
    assert C(t).startswith('0'*k) and C(t)[k]!='0' and C(t-2)[1]!='0'
    print(t,k,4*k-1,s,C(t-3)[:len(s)-3],X(t-1)[:2*k+2])
 validate()
