"""Space shift test for 1D binary radius-one cellular automata. Python 3.10+."""
from functools import lru_cache
from math import gcd,lcm
def ruleflip(R):
    return int(f'{R:08b}'[::-1],2)

@lru_cache(None)
def formula(R):
    # Mobius transform for the Boolean rule on differences from background.
    assert R%2==0
    coeff=[(R>>j)&1 for j in range(8)]
    for k in (1,2,4):
        for j in range(8):
            if j&k: coeff[j]^=coeff[j^k]
    return tuple(i for i,x in enumerate(coeff) if x)
def raw(R,x):
    # Leftmost bit is position 0. On output the leftmost bit is position -1.
    if R==110: return ((x<<1)|x)^((x<<2)&(x<<1)&x)
    if R==124: return ((x<<1)|(x<<2))^((x<<2)&(x<<1)&x)
    a,b=x<<2,x<<1
    f=(0,x,b,x&b,a,a&x,a&b,a&x&b)
    v=0
    for j in formula(R):v^=f[j]
    return v
def states(R):
    a=1; bg=0; flip=ruleflip(R)
    trans=[(r^(255*(r&1)),r&1) for r in (R,flip)]
    while True:
        yield a,bg
        r,bg=trans[bg]
        a=raw(r,a)
def row(R,t):
    it=states(R)
    for _ in range(t):next(it)
    return next(it)

def window(a,bg,lo,n):
    mask=(1<<n)-1
    return (((a>>lo if lo>=0 else a<<(-lo))&mask)^(bg*mask))
def packets(a,bg,L):
    # a: row xor background. x_i^x_{i+L} is bit i+L of D (origin at row start)
    D=a^(a<<L)
    blocks=[]
    small=(1<<(2*L))-1
    while D:
        first=(D&-D).bit_length()-1
        v=(D>>first)&small
        last=first+v.bit_length()-1
        D^=v<<first
        if D and (D&-D).bit_length()-1-last<=4*L:return None
        blocks.append((first-L,last-L,window(a,bg,first-L,last-first+1+L)))
    return blocks

def normal(p,bg):
    return (bg,tuple((b-a,w) for a,b,w in p))
def check(R,L,T,P):
    if L<3 or T<0 or P<=0:raise ValueError
    it=states(R)
    for _ in range(T):next(it)
    first=None
    for u in range(P+1):
        a,bg=next(it)
        p=packets(a,bg,L)
        if p is None:return None
        if first is None:
            first=p
            key=normal(p,bg)
        if len(first)!=len(p):return None
    if normal(p,bg)!=key:return None
    dx=[y[0]-x[0]-P for x,y in zip(first,p)]
    if dx!=sorted(dx) or any(abs(x)>P for x in dx):return None
    return dx

def search(R,T,limit,steps,top=8):
    it=states(R)
    for _ in range(T):next(it)
    a,bg=next(it)
    sizes=sorted(((a^(a<<i)).bit_count(),i) for i in range(3,limit+1))
    for _,L in sizes[:top]:
        p=packets(a,bg,L)
        if p is None:continue
        k=normal(p,bg)
        stream=states(R)
        for _ in range(T+1):next(stream)
        for P in range(1,steps+1):
            z,f=next(stream)
            h=packets(z,f,L)
            if h is None or len(p)!=len(h):break
            if normal(h,f)==k:
                dx=[y[0]-x[0]-P for x,y in zip(p,h)]
                if dx==sorted(dx) and all(abs(x)<=P for x in dx):
                    return L,T,P,dx
                break
    return None
if __name__=='__main__':
    for R in range(256):
        x=search(R,256,48,128,24)
        if x is None:x=search(R,2048,160,360,24)
        if x is None: x=search(R,16384,1024,40000,4)
        print(R,x,flush=True)
