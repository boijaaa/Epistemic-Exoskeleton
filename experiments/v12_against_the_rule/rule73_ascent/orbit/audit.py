"""Read all recorded r_0,...,r_63 in chunks, including one look-ahead layer."""
from pathlib import Path
import sys,numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'exact'))
from theorem import A,B,table
T=np.memmap(sys.argv[1] if len(sys.argv)>1 else 'long.bin',dtype=np.uint64,mode='r')
N=len(T)-2
assert N>=1000
def row(s,w=36):
    a,b=int(T[s]),int(T[s+1])
    return ''.join('0' if a>>i&1 else '1' if b>>i&1 else '2' for i in range(1,w+1))
def pulse(t):return (T[t]&2)!=0
def match(t,i,x):
    a=T[t] if x=='0' else T[t+1] if x=='1' else ~(T[t]|T[t+1])
    return ((a>>i)&1)!=0
def take_first(t):return int(t[0]) if len(t) else None
counts={};first={};classes={};hits=0;done=0;maxL={A:0,B:0};records={}
def save(key,t):
    if not len(t):return
    counts[key]=counts.get(key,0)+len(t)
    first.setdefault(key,take_first(t))
# Centered lattice at odd s has a black at every i=3 mod 6.
# At even s-1 it is i=0 mod 6. The last black must also be white next time.
def lattice(t,p,h):
    k=6*h
    mask=(1<<(k+1))-1
    offset=3 if p==A else 0
    black=sum(1<<i for i in range(offset,k+1,6))
    c=t if p==A else t-1
    same=(T[c]&mask)==mask^black
    if p==B:same&=((T[t]>>k)&1)!=0
    return same
for start in range(1,N+1,2000000):
    t=np.arange(start,min(start+2000000,N+1),2)
    assert np.all((T[t]&1)==1) and not np.any(T[t]&T[t+1])
    # Every completely observed even-start run that follows a 3.
    y=t[t+5<=N]
    active=y[pulse(y+2)&pulse(y+5)]
    k=0
    while len(active):
        active=active[active+(8+2*k)<=N]
        ring=pulse(active+(7+2*k))
        ended=active[~ring]
        assert pulse(ended+(8+2*k)).all()
        if len(ended):
            done+=len(ended)
            records.setdefault(k,int(ended[0])+5)
            if k>=5:
                assert (np.logical_or(lattice(ended,A,1),lattice(ended,B,1))).all()
            assert k%9!=8
        k+=1
        active=active[ring]
    for p in (A,B):
        c=t
        for i in range(1,64):
            ok=match(c,i,p[(i-1)%6])
            if i>=7:
                m,r=divmod(i-1,6)
                q=c[~ok]
                n=0
                for d,(_,_,offset) in table[p][r].items():
                    v=q[match(q,i,d)]
                    n+=len(v)
                    k=9*m+offset
                    save((p,i-1,d,k),v)
                    v=v[v+8+2*k<=N]
                    assert np.all(pulse(v+2)&pulse(v+5)&pulse(v+8+2*k))
                    for j in range(1,k+1):assert pulse(v+5+2*j).all()
                    assert not pulse(v+7+2*k).any()
                    hits+=len(v)
                assert n==len(q)
            c=c[ok]
            if i%6==0:
                save((p,i//6),c)
                assert np.array_equal(c,t[lattice(t,p,i//6)])
            if not len(c):break
            maxL[p]=max(maxL[p],i)
        assert not len(c),'extend the recorded width'
print('last time',N,'completed even runs',done,'verified prefix predictions',hits)
for p in (A,B):
    print('word',p,'max matched digits',maxL[p])
    for m in range(1,maxL[p]//6+1):
        key=(p,m)
        print('at_least',m,counts[key],first[key],row(first[key]))
    for key in sorted(k for k in counts if len(k)==4 and k[0]==p):
        print('exact',*key,counts[key],first[key])
print('first starts of each exact k')
for k in sorted(records):print(k,records[k])
if records:
    k=max(records);s=records[k]-5
    print('max k',k,'s',s,'t',s+5,'last',s+5+2*k,'next',s+8+2*k)
    for i in range(s-4,s+6):print(i,row(i))
