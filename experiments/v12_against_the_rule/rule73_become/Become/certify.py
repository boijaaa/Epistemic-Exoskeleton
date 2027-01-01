"""A finite invariant, plus independent bottom-up witnesses via direct seed evolution."""
def image(v,n):
    return (~(v | (v>>1) | (v>>2))) & ((1<<n)-1) | ((v>>1)&(v^(v>>2))&((1<<n)-1))
def closure(n):
    mask=(1<<n)-1
    S=[{0},{0}]
    for i in range(n): S[i%2].add(1<<i)
    count=0
    while True:
        T=[s.copy() for s in S]
        for p in range(2):
            for v in S[p]:
                for b in range(4):
                    w=v+ (b<<n)
                    if (w>>2) in S[p] and ((w>>1)&mask) in S[1-p]:
                        T[1-p].add(image(w,n))
        if T==S:break
        count+=1; S=T
    return S[0]|S[1],count
def direct(h,end):
    # expanding [-t,t], zero bit at -t
    row=1;seen=set()
    for t in range(end+1):
        if t%h==0:
            v=row<<(2*h)
            for j in range(2*t+2*h+1):
                seen.add((v>>j)&((1<<(2*h+1))-1))
        pad=t%2
        z=row<<2
        if pad:z|=3|(3<<(2*t+3))
        row=image(z,2*t+3)
    return seen
for h,last in [(2,10),(4,96),(8,2736)]:
    n=h*2+1
    a,rounds=closure(n)
    b={int(x):int(y) for x,y in map(str.split,open('table%d.txt'%h))}
    c=direct(h,last)
    assert a==set(b)==c
    for v,y in b.items():
        for j in range(h):v=image(v,n-2*(j+1))
        assert v==y
    print('h',h,'width',n,'rounds',rounds,'upper=observed=table',len(a),'all outputs exact')
    print('length 1..n',*[len({v&((1<<k)-1) for v in a}) for k in range(1,n+1)])
