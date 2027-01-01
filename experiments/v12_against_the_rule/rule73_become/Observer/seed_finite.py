"""All 256 candidate coarse rules, full single-black trajectory up to a finite horizon.
Python ints pack the states for all rules. No external data.
"""
FULL=(1<<256)-1
MASK=[sum(1<<g for g in range(256) if (g>>j)&1) for j in range(8)]

def update(a,b,c):
    # Bit g gives the next value for rule g on the g-th input triple.
    x=0
    for j,m in enumerate(MASK):
        x|=m & (a if j&4 else ~a) & (b if j&2 else ~b) & (c if j&1 else ~c)
    return x

def targets(K):
    y=(FULL,);b=0
    for _ in range(K+1):
        s=(b,b)+y+(b,b)
        yield s[1:-1]
        y=tuple(update(a,v,c) for a,v,c in zip(s,s[1:],s[2:]))
        b=update(b,b,b)

def trial(n,K,Y):
    # Coordinate i uses bit M+i in the fine lattice, with an ample left margin.
    M=2*n*(K+4)
    X=1<<M
    mask=(1<<n)-1
    active={j:(FULL,{}) for j in range(n)}
    for k in range(K+1):
        for j in list(active):
            alive,seen=active[j]
            for i in range(-k-1,k+2):
                word=(X>>(M+n*i-j))&mask
                val=Y[k][k+1+i]
                if word in seen:alive&=~(val^seen[word])
                else:seen[word]=val
                if not alive:break
            if not alive:del active[j]
            else:active[j]=alive,seen
        if not active:return k
        for _ in range(n):
            X=~((X<<1)|X|(X>>1))|(X&((X<<1)^(X>>1)))
    raise AssertionError((n,K,sorted(active)))

if __name__=='__main__':
    K=450
    Y=list(targets(K))
    for n in range(2,25):
        k=trial(n,K,Y)
        print('n',n,'all alignments and all 256 rules excluded by coarse step',k,flush=True)
