"""Row annihilator over F_2[z]. Python 3.10+ standard library.
The coefficient at z^j is position -t+j of row t. Time 0 is a single black cell.
"""
from functools import reduce
from operator import xor

def step(x,t,rule):
    # Output bit n sees old bits n-2,n-1,n. The exterior is homogeneous.
    bg=(t&1) if (rule&1 and rule<128) else int(t>0 and rule&1)
    cutoff=(1<<(2*t+3))-1
    a=(x<<2)|(3*bg)
    b=(x<<1)|(bg*((1<<(2*t+2))|1))
    c=x|(bg*(3<<(2*t+1)))
    if rule==73:
        return ((~(a|b|c))|(b&(a^c)))&cutoff
    return reduce(xor,((a if k&4 else ~a)&(b if k&2 else ~b)&(c if k&1 else ~c)
                        for k in range(8) if (rule>>k)&1),0)&cutoff

def rows(tmax,rule):
    t=0;x=1;out=[x]
    while t<tmax:
        x=step(x,t,rule);t+=1;out.append(x)
    return out

def delta(values,p):
    """Apply S_p+z^j for j in [0,2p] to a sequence of consecutive rows."""
    for j in range(2*p+1):
        values=[(a<<j)^b for a,b in zip(values,values[p:])]
    return values

def direct(values,p):
    """Independent definition by expanding every term of the product."""
    ans=0
    for subset in range(1<<(2*p+1)):
        delay=0;power=0
        for j in range(2*p+1):
            if (subset>>j)&1:power+=j
            else:delay+=p
        ans^=values[delay]<<power
    return ans

def scan(Tmax,p,rule=73):
    return delta(rows(Tmax+(2*p+1)*p,rule),p)

if __name__=='__main__':
    for rule in (0,90,170,204,255,73):
        for p in (1,2,3,4):
            values=rows(40+(2*p+1)*p,rule)
            a=delta(values,p)
            assert all(a[t]==direct(values[t:],p)for t in range(8))
            if rule in (0,170,204,255):assert not any(a[1:])
        print('Rule',rule,'p 1..4, expansion agrees, 0 residuals at p=4:',a[1:].count(0),'/ 40')
    # A hand-written description with nonconstant interior words and 2 gaps.
    def word(s):return int(('1'+'01'*s+'01'+'1010'*s)[::-1],2)
    assert not any(delta([x for s in range(100) for x in (word(s),0,0)],3))
    print('Two repeated words with speeds 0,2,6: passed')
    for p in (7,14,21,28,35,42):
        limit=1000
        a=scan(limit,p)
        assert len(a)==limit+1 and a.count(0)==0
        print('Rule 73, p',p,'T=0..',limit,'nonzero',len(a),'min weight',min(x.bit_count()for x in a))
