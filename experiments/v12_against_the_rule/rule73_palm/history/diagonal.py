"""No external input. Construct entire seed history in order of s=t+2i."""
from collections import deque
from itertools import product

def rows(S):
    old=deque(maxlen=4)
    for s in range(S+1):
        u=[None]*(s//2+1)
        u[0]=s%2
        if s>=2:
            u[-1]=1-s%2
            for i in range(len(u)-2,0,-1):
                u[i]=int(not (old[-1][i] or (old[-2][i] and (old[-4][i-1]^u[i+1]))))
        yield u
        old.append(u)
def check(T):
    a=list(rows(T+2))
    def F(i,t):return a[t+2*i][i]
    def J(i,t):return F(i,t)*F(i+1,t)
    # independent direct Rule 73 update. The artificial boundary cannot enter the cone.
    m=T+8
    mask=(1<<(2*m+1))-1
    x=1<<m
    for t in range(T+1):
        val=x>>m
        for i in range((T+2-t)//2+1):
            assert F(i,t)==1-((val>>(2*i))&1)
        x=(~(x|x<<1|x>>1)|(x&((x<<1)^(x>>1))))&mask
    print('diagonal and raw seed colors agree through',T)
    peak=-1
    for t in range(3,T+1,2):
        if not J(0,t):continue
        r=0
        while 3*(r+1)<=t and J(r+1,t-3*r-3):r+=1
        if r>peak:print('R,T',r,t);peak=r
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    check(2400)
