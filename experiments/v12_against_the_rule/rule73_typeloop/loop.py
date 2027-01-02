from itertools import combinations,product
# Independent source of observations. Bit 0 is the leftmost cell.
N=8192
mask=(1<<(2*N+41))-1
a=1<<(N+20)
rows=[]
for t in range(N+1):
    rows.append(a)
    l,r=a<<1,a>>1
    a=(~(l|a|r)|(a&(l^r)))&mask
def window(t,x,w):
    return (rows[t]>>(N+20+x-w//2))&((1<<w)-1)
def samples(lo,hi):
    return sorted({(window(t,x,11),tuple(window(t+j,x,1) for j in range(1,6))) for t in range(lo,hi) for x in range(-t-6,t+7)})
train=samples(0,64)
test=samples(64,768)
print('train,test,novel',len(train),len(test),len(set(test)-set(train)))
def fit(data,h,bank):
    # Counterexample guided synthesis. Only shifts with full support.
    features=[(i,x) for i,(r,f) in enumerate(bank) for x in range(r-5,6-r)]
    bits=[sum(f(w,5+x)<<j for j,(w,y) in enumerate(data)) for i,x in features for r,f in [bank[i]]]
    Y=sum(y[h-1]<<j for j,(w,y) in enumerate(data))
    M=(1<<len(data))-1
    count=0
    for k in (1,2,3):
        for ids in combinations(range(len(bits)),k):
            count+=1
            cells=[M]
            for i in ids:
                cells=[c&~bits[i] for c in cells]+[c&bits[i] for c in cells]
            if any(c&Y and c&~Y for c in cells):continue
            table=sum(bool(c&Y)<<i for i,c in enumerate(cells))
            args=[features[i] for i in ids]
            def op(w,p):
                return table>>sum(bank[i][1](w,p+x)<<j for j,(i,x) in enumerate(args))&1
            return (max(bank[i][0]+abs(x) for i,x in args),op),args,table,count,len([c for c in cells if c])
    return None,None,None,count,0
base=[(0,lambda w,p:w>>p&1)]
def exact(op,h):
    for w in range(2048):
        z=w
        for _ in range(h):
            z=sum(((73>>((z>>i)&7))&1)<<i for i in range(10))
        if op(w,5)!=(z>>(5-h)&1):return w
for mode in ['reset','once','inherit']:
    bank=base[:]
    for h in range(1,6):
        result,args,tab,c,n=fit(train,h,bank)
        print(mode,h,args,tab,c,n,end=' ')
        if result:
            f=result[1]
            fail=sum(f(w,5)!=y[h-1] for w,y in test)
            print('test errors',fail,'first arbitrary mismatch',exact(f,h))
            if not fail and (mode=='inherit' or mode=='once' and h==1):bank.append(result)
        else:print('no fit')
# Blind temporal synthesis on individual spatial columns
for x in range(1,7):
    def series(lo,hi):
        return sorted({(sum(window(t+i,x,1)<<i for i in range(11)),tuple(window(t+10+j,x,1) for j in range(1,6))) for t in range(lo,hi)})
    tr,va,te=series(0,1000),series(1016,2000),series(2016,8177)
    bank=base[:]
    for h in range(1,6):
        result,args,tab,c,n=fit(tr,h,bank)
        if result:
            f=result[1]
            v,e=[sum(f(w,5)!=y[h-1] for w,y in d) for d in [va,te]]
            print('column',x,h,args,tab,v,e,len(te))
            if not v:bank.append(result)
# Learn a circuit from white indicators on even cells, two successive frames
def events(lo,hi):
    return sorted({tuple(1-window(t+d,2*(x+j),1) for d in [-1,0] for j in [-1,0,1])+(1-window(t+1,2*x,1),) for t in range(lo,hi) for x in range(-t//2-2,t//2+3)})
D=events(1,6)
E=events(7,1024)
def consistent(ids):
    return len({tuple(z[i] for i in ids) for z in D})==len({tuple(z[i] for i in ids)+z[-1:] for z in D})
ids=next(ids for k in range(7) for ids in combinations(range(6),k) if consistent(ids))
print('support',ids,len(D),len(E),len(set(E)-set(D)))
def circuit(vals):
    if len(vals)==1:
        if vals[0][1]==[z[-1] for z in D]:yield vals[0][0]
        return
    for i,j in combinations(range(len(vals)),2):
        for b in range(1,15):
            if b in (3,5,10,12):continue
            v=[b>>(2*x+y)&1 for x,y in zip(vals[i][1],vals[j][1])]
            rest=[p for k,p in enumerate(vals) if k not in (i,j)]
            yield from circuit(rest+[((b,vals[i][0],vals[j][0]),v)])
def apply(tree,z):
    if isinstance(tree,int):return z[tree]
    b,l,r=tree
    return b>>(2*apply(l,z)+apply(r,z))&1
trees=list(circuit([(i,[z[i] for z in D]) for i in ids]))
print('trees',len(trees),trees[:1],sum(any(apply(p,z)!=z[-1] for z in E) for p in trees))
# Local counterexamples for unrestricted initial rows, independent 2 step check
def step(z):return [73>>(4*a+2*b+c)&1 for a,b,c in zip(z,z[1:],z[2:])]
def check(z):
    q=step(z)
    return tuple(1-x for x in (z[1],z[3],z[5],q[0],q[2],q[4],step(q)[1]))
print('unrestricted errors',sum(apply(trees[0],check(z))!=check(z)[-1] for z in product(range(2),repeat=7)))
for width in [0,2,8,32]:
    seq=[window(t,0,2*width+1) for t in range(N+1)]
    for k in range(1,1025):
        if not any(seq[i:i+k]==seq[-k:] for i in range(len(seq)-k)):
            print('unique trailing block',width,k,'latest onset excluded',N-k+1-4096)
            break
for end in (3,4,5,6):
    D=events(1,end)
    sizes=[s for k in range(7) for s in combinations(range(6),k) if consistent(s)]
    ids=sizes[0]
    ts=list(circuit([(i,[z[i] for z in D]) for i in ids]))
    print('through',end-1,'minimum inputs',len(ids),'trees on first support',len(ts),'next frame rejected',sum(any(apply(p,z)!=z[-1] for z in events(end,end+1)) for p in ts))
# Countdown states at time t-1, 0 means ringing
for states in product(range(3),repeat=3):
    l,c,r=[int(x==0) for x in states]
    now=int(states[1]==1)
    expected=int(states[1]==2 or (c and l==r))
    assert all(apply(p,[l,c,r,None,now,None])==expected for p in trees)
print('27 clock triples verified')
