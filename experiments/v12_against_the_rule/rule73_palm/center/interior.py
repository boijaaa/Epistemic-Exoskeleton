"""Exact periodic completion of symmetric Rule 73 clock interiors. Python 3.10+."""
from functools import lru_cache
import csv,sys

def blocks(n):
    if n==0:yield ()
    for k in range(1,n-1):
        for h in range(1,n-k):
            for rest in blocks(n-k-h-1):yield ((k,h),)+rest

def center(a):
    # Frame t=0 is the last even firing of the previous block.
    p=x=0
    for k,h in a:
        for j in range(k):x|=1<<(p+3+2*j)
        for j in range(h):x|=1<<(p+2*k+4+2*j)
        p+=2*(k+h+1)
    return (x & ((1<<p)-1))|1

def decode(x,q):
    t=0
    out=[]
    assert x&1
    while t<q:
        assert x>>t&1 and not x>>((t+2)%q)&1
        t+=3
        k=h=1
        while x>>((t+2)%q)&1:t+=2;k+=1
        t+=3
        while t<q and x>>((t+2)%q)&1:t+=2;h+=1
        out.append((k,h))
    assert t==q
    return tuple(out)

def candidates(q,mask,required):
    # Enumerate all clock words y with y AND mask = required.
    forbidden=mask^required
    def rec(t,y,end):
        if t==end:
            if not required&~y:yield y
            return
        if t>=q or (forbidden>>t)&1:return
        y|=1<<t
        if not required>>(t+1)&1:
            yield from rec(t+2,y,end)
            if not required>>(t+2)&1:yield from rec(t+3,y,end)
    for start in range(3):yield from rec(start,0,q+start)

def text(x,q):return format(x,'0%db'%q)[::-1]

def verify(a,q,cols,start):
    # Positions >=start repeat until len(cols)-1, then restart at start.
    def fire(i,t):
        i=abs(i)
        if i>=start:i=start+(i-start)%(len(cols)-start)
        return cols[i]>>(t%q)&1
    def X(i,t):
        j=i//2
        return (fire(j,t-1)&fire(j+1,t-1)) if i%2 else 1-fire(j,t)
    assert decode(cols[1],q)==a
    for t in range(q):
        assert fire(0,t)==t%2
        for i in range(2*len(cols)+4):
            u=4*X(i-1,t)+2*X(i,t)+X(i+1,t)
            assert X(i,t+1)==(u in (0,3,6))

def solve(q):
    alt=((1<<q)-1)//3
    odd=alt*2
    ws=set(candidates(q,0,0)) if q<=24 else None
    @lru_cache(None)
    def options(x,r):
        yy=tuple(candidates(q,x,r))
        if ws is not None:assert set(yy)=={y for y in ws if x&y==r}
        return yy
    def classify(a):
        x=center(a)
        assert decode(x,q)==a
        root=(x,x&odd)
        ids={root:0};nodes=[root];parents=[-1];adj=[]
        def path(i):
            res=[]
            while i>=0:res.append(nodes[i][0]);i=parents[i]
            return [odd]+res[::-1]
        for i,(x,m) in enumerate(nodes):
            if x in (odd,alt):
                c=path(i)
                return 'P',0,c+c[-2:0:-1],None
            r=(m ^ ~((x>>2)|(x<<(q-2))))&x
            adj.append([])
            for y in options(x,r):
                z=(y,r)
                if z not in ids:
                    ids[z]=len(nodes);nodes.append(z);parents.append(i)
                adj[i].append(ids[z])
        # Remove sinks. The remaining vertices each admit an infinite walk.
        out=list(map(len,adj));dead=[i for i,d in enumerate(out) if d==0]
        back=[[] for _ in nodes]
        for i,e in enumerate(adj):
            for j in e:back[j].append(i)
        for i in dead:
            for j in back[i]:
                out[j]-=1
                if out[j]==0:dead.append(j)
        if not out[0]:
            # Reverse topological order. Each edge appends one clock column.
            extent=[1]*len(nodes)
            for i in dead:
                extent[i]=1+max((extent[j] for j in adj[i]),default=0)
            return 'N',None,[],extent[0]
        h={};i=0;c=[odd]
        while i not in h:
            h[i]=len(c);c.append(nodes[i][0])
            i=next(j for j in adj[i] if out[j])
        return 'T',h[i],c,None

    for a in blocks(q//2):
        if any(a[i:]+a[:i]<a for i in range(1,len(a))):continue
        tag,b,c,width=classify(a)
        if tag!='N':verify(a,q,c,b)
        yield a,tag,b,c,width

def main(n):
    if not __debug__:raise ValueError('Run without -O')
    with open('interior.csv','w',encoding='utf-8',newline='') as fp:
        w=csv.writer(fp)
        w.writerow(['q','kh','class','tail_start','space_period','max_index_N','f0 f1 ...'])
        print('q total P T N')
        for q in range(6,n+1,2):
            counts=dict(P=0,T=0,N=0)
            for a,kind,b,cols,width in solve(q):
                counts[kind]+=1
                w.writerow([q,' '.join('%d:%d'%v for v in a),kind,b,len(cols)-b if cols else None,width,' '.join(text(x,q) for x in cols)])
            print(q,sum(counts.values()),*counts.values(),flush=True)

if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 36)
