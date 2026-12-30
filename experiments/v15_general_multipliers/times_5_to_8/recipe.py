"""Generate and check v0.14 Recipe.Plan witnesses. No third-party dependencies.
Run without -O (the assertions are the certificate verifier)."""
import json
from pathlib import Path
from collections import Counter,defaultdict
from pattern import pattern,rows,cap,length
if not __debug__:
    raise RuntimeError("Please run without -O")
ROOT=Path(__file__).resolve().parent
PLANS=json.loads((ROOT/'plans.json').read_text())
OLD=json.loads((ROOT/'blocks11.json').read_text())
# r,d,u,p : designated scene (r,d), server (u,p), using physical labels.
# The verifier uses only the certificates, independent of the seed search.
def verify(b,m,R,D,tasks,old=False,induction=True):
    assert sorted(R)==list(range(m)) and sorted(D)==list(range(b)) and D[0]==0
    Q=OLD[str(m)] if old else pattern(b,m)
    assert sum(map(len,Q))==cap(b,m)
    grp={}
    for i,L in enumerate(Q):
        assert sorted(sum(L,[]))==list(range(b))
        for B in L:
            C=tuple(D[x] for x in B)
            for q in C:grp[R[i],q]=C
    def T(u,p):return (m*p+u)//b
    Ts=[(r,p) for r in range(m) for p in range(b)]
    assert len(set(Ts))==m*b==len(grp)
    assert Counter(T(*v) for v in Ts)==Counter(r for r,p in Ts)
    srv={};des=set();servers=set()
    for r,d,u,p in tasks:
        assert (u,p) in grp and T(u,p)==r and (u,p) not in servers
        servers.add((u,p))
        des.add((r,d))
        for j in grp[r,d]:
            assert (r,j) not in srv
            srv[r,j]=(u,p)
    assert len(des)==len(tasks) and servers.isdisjoint(des)
    assert {srv[t] for t in des}==servers==set(srv.values())
    assert all(t in srv or len(grp[t])==1 for t in Ts)
    assert Counter(srv.get(t,t)[0] for t in Ts if t not in des)==Counter(t[0] for t in Ts if t not in des)
    for r in range(m):
        assert (r,0) in des and srv[r,0][0]==r and T(r,0)==0
        s=srv[r,0]
        if r: assert srv.get(s,s)[0]==r
    assert 1+len(Ts)+len(srv)-len(des)==length(b,m)
    if not old and induction:
        for i,L in enumerate(Q):
            for B in L:
                if 0 in B:continue
                if len(B)==1:
                    assert (R[i],D[B[0]]) not in des
                elif m!=5 and b%2 and len(B)==3:
                    assert B==[1,3,b-1] and any((R[i],D[x]) in des for x in (1,3))
                elif m!=5 and b%2==0 and len(B)==2 and min(B)<=5<max(B):
                    assert (R[i],D[min(B)]) in des
    return Ts,srv,des,servers

# Positive z labels 1..2m, 0 parity means even z. (m,h_even,h_odd).
# Each entry: two z positions per pair-row target, then two per singleton target.
BANDS={
 (5,1,2):[(8,6),(9,4),(10,2),(1,3),(5,7)],
 (5,2,1):[(2,8),(9,6),(10,4),(1,3),(5,7)],
 (6,3,3):[(1,2),(3,4),(5,6),(7,8),(9,10),(11,12)],
 (7,2,3):[(9,8),(11,6),(13,4),(12,10),(14,2),(1,3),(5,7)],
 (7,3,3):[(11,4),(9,6),(5,12),(7,10),(13,8),(14,2),(1,3)],
 (8,3,3):[(11,8),(13,6),(9,12),(15,10),(16,4),(2,14),(1,3),(5,7)]}

def layout(m,h,k):
    bands=BANDS[m,h,k]
    assert sorted(sum(bands,()))==list(range(1,2*m+1))
    low=set(sum(bands[h+k:],()))
    extra={(5,1,2):[8],(7,3,3):[9,11],(8,3,3):[11,13]}.get((m,h,k),[])
    W={}
    for parity,t in enumerate([h,k]):
        for d in range(1,2*t,2):
            ports=[]
            for z in range(2-parity,2*m+1,2):
                a=z-d
                flip=(a in low or (d==1 and a in extra))
                ports.append(a if flip else z)
            W[parity,d]=ports
    for i,band in enumerate(bands):
        supply=[c for c,Y in W.items() for z in band if z not in Y]
        if i<h+k:
            assert len(supply)==m and list(W)[i] in supply,(m,h,k,band,supply)
        else: assert not supply
    return bands,W

def extend(b,m,R,D,tasks):
    N=b+2*m
    # Odd b (and all x5): append. Even b, m>=6: insert after index 5.
    end=(m==5 or b%2==1)
    assert end or b>=12
    def loc(z):return b-1+z if end else 6+2*m-z
    def lift(p):return p+2*((m*p+m-1)//b)
    def move(i):return i if end or i<=5 else i+2*m
    P=pattern(N,m)
    E=[None]*N
    for i,p in enumerate(D):E[move(i)]=lift(p)
    T=[[r,lift(d),u,lift(p)] for r,d,u,p in tasks]
    # Record new pairs by their later z endpoint, never a pre-existing designation.
    bandspec={};single=[]
    for i,L in enumerate(P):
        new=[g for g in L if 0 not in g and len(g)==2 and
             1<=((max(g)-b+1) if end else (6+2*m-min(g)))<=2*m]
        if not new:
            single.append(R[i]);continue
        d=new[0][1]-new[0][0]
        zs=sorted((g[1]-b+1 if end else 6+2*m-g[0]) for g in new)
        par=zs[0]%2
        assert zs==list(range(2-par,2*m+1,2))
        assert sorted(new)==sorted(sorted([loc(z),loc(z-d)]) for z in zs)
        bandspec[par,d]=R[i]
    h=sum(par==0 for par,d in bandspec);k=len(bandspec)-h
    bands,W=layout(m,h,k)
    assert set(W)==set(bandspec)
    order=[bandspec[c] for c in W]+single
    slots=defaultdict(list)
    for i,(z1,z2) in enumerate(bands):
        target=order[i]
        for z,p in zip((z1,z2),[(target+1)*b//m+2*target+j for j in (0,1)]):
            E[loc(z)]=p
            for c,Y in W.items():
                if z not in Y:slots[target].append((bandspec[c],p))
    hub={r:p for r,d,u,p in T if d==0}
    for c,Y in W.items():
        r=bandspec[c];pool=slots[r]
        # Give priority to the group containing the old self-server.
        jobs=[(E[loc(y)],{E[loc(z)],E[loc(z-c[1])]}) for z,y in zip(range(2-c[0],2*m+1,2),Y)]
        jobs.sort(key=lambda t:hub[r] not in t[1])
        pool.sort(key=lambda t:t[0]!=r)
        assert len(jobs)==len(pool)==m and pool[0][0]==r
        for (d,_),(u,p) in zip(jobs,pool):
            T.append([r,d,u,p])
    return R,E,T

def plan(b,m,old=False):
    if old:
        assert b==11
        return PLANS[f'old{m},11']
    a=b
    while f'{m},{a}' not in PLANS and a>m:a-=2*m
    assert a>m
    R,D,J=PLANS[f'{m},{a}']
    while a<b:
        R,D,J=extend(a,m,R,D,J);a+=2*m
    return R,D,J

if __name__=='__main__':
    for key in BANDS:layout(*key)
    for key,(R,D,J) in PLANS.items():
        m,b=map(int,key.removeprefix('old').split(','))
        verify(b,m,R,D,J,key.startswith('old'),b!=10 or m==5)
        if not key.startswith('old') and (b!=10 or m==5):
            for _ in range(3):
                R,D,J=extend(b,m,R,D,J);b+=2*m
                verify(b,m,R,D,J)
    print('Plan certificates OK',len(PLANS))

def output(b,m,w):
    r=0
    y=[]
    for p in w:
        r,q=divmod(m*p+r,b)
        y.append(q)
    return y

def example(b,m,old=False):
    """Read order, least significant digit first. Append q0=0 as in Recipe.realize."""
    if not old and (b,m) in SMALL:
        return list(map(int,SMALL[b,m]))
    R,D,J=plan(b,m,old)
    Ts,srv,des,servers=verify(b,m,R,D,J,old,b!=10 or m==5)
    edges=defaultdict(list)
    for t in Ts:
        r,p=t
        target=t if t in servers else (m*p+r)//b
        if t not in srv:
            u,word=r,[p]
        elif t in des:
            u,word=srv[t],[p]
        else:
            u,word=srv[t][0],[srv[t][1],p]
        edges[u].append((target,word))
    stack=[(0,[])];words=[]
    while stack:
        u,_=stack[-1]
        if edges[u]:stack.append(edges[u].pop())
        else:words.append(stack.pop()[1])
    assert len(words)==m*b+1
    w=[p for a in reversed(words) for p in a]+[0]
    assert len(w)==length(b,m)
    r=0;seen=set()
    for p,q in zip(w,w[1:]):
        seen.add(((r,p),q))
        r=(m*p+r)//b
    assert r==0 and {v for v,q in seen}==set(Ts)
    assert all((s,t[1]) in seen for t,s in srv.items())
    return w

# Short base cases, v0.13 check.py FOUND_OTHER, in read order.
SMALL={
    (6, 5): "032305033435302242114433133544502521011451500",
    (7, 6): "1063100252234420232646243605603402654041456125164466115321425501",
    (8, 6): "2343560517245232614034156511675061276400632037013540444277473075267317112",
    (8, 7): "1305135024154306775650206422441212735576360063242774552126077014262565617233537714301",
}
