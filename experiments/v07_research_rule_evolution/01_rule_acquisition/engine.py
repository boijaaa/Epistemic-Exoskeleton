"""Paired, finite-budget counterexample search. All decisions use observed data only."""
from functools import lru_cache
import random
import original as src
import alpha, beta
from alpha_free import decide as alpha_free

FEATURES = ['used','streak','last_label','observed_ones','surviving',
            'stay_proof','switch_proof','stay_balance','switch_balance',
            'same_input','stay_known','switch_known','last_was_L']
SCHEDULES = ['s%02d'%j for j in range(32)]
POLICIES = ['free','cap3','cap1','cap2','cap4','cap5','strict_free','strict_cap3',
            'learn','clock','alpha','alpha_free','beta','beta_cap3'] + SCHEDULES
SWAP={'L':'H','H':'L'}
GROUPS = [src.kind(i,3) for i in range(256)]
@lru_cache(None)
def stock():
    return src.stock(3)

def generate(split, seed):
    k=4 if split=='transfer' else 3
    rng=random.Random(seed)
    parts=src.cells(rng.sample(range(8),k))
    order=rng.sample(range(256),256)
    if k==4:
        while True:
            i=rng.getrandbits(16)
            if src.kind(i,4)=='middle' and all(any((i>>j ^ i>>(j^(1<<b)))&1 for j in range(16)) for b in range(4)):
                break
        tables=[i]
    else:
        tables=range(256)
    for i in tables:
        yield i, GROUPS[i] if k==3 else 'four',src.ones_of(i,parts),order[:8],tuple(order[32:128])

def proposals(pool,one,zero,left,strict):
    # scores as in original.choose, with directional alternatives
    V=stock()[1]; n=left.bit_count()
    bestL=bestH=(-1,-1,-1000,0,0)
    altL=altH=(-1,-1,-1000,0,0)
    for i,x in enumerate(pool):
        y=(left & V[x]).bit_count()
        s=min(y,n-y)
        low=zero & src.UP[x]
        high=one & src.DOWN[x]
        assert not (low and high)
        a=(y if low else 0,s,-i,x,y)
        b=(n-y if high else 0,s,-i,x,y)
        if a>bestL: bestL=a
        if b>bestH: bestH=b
        if strict:
            if low and a>altL: altL=a
            if high and b>altH: altH=b
    if strict and altL[0]>=0 and altH[0]>=0:
        bestL,bestH=altL,altH
    def public(z):
        return (z[3],z[0],z[4],-z[2])
    return public(bestL),public(bestH),n,'L' if bestL>=bestH else 'H'

def streak(h):
    k=0
    for d,x,b in reversed(h):
        if d!=h[-1][0]: break
        k+=1
    return k

def features(h,node,prop):
    one,zero,left,pool=node
    L,H,n,_=prop
    last=h[-1][0]
    z=[len(h),streak(h),h[-1][2],one.bit_count(),n]
    a,b=(L,H) if last=='L' else (H,L)
    den=max(1,n)
    z.extend([a[1]/den,b[1]/den,min(a[2],n-a[2])/den,min(b[2],n-b[2])/den,int(a[0]==b[0])])
    def known(direction,x):
        return (zero & src.UP[x] if direction=='L' else one & src.DOWN[x]).bit_count()
    return z+[known(last,a[0]),known(SWAP[last],b[0]),int(last=='L')]

def decide(name,initial,h,node,prop,models):
    L,H,n,g=prop
    if not h: return g
    last=h[-1][0]
    if name=='free':return g
    if name.startswith('cap'):
        return SWAP[last] if streak(h)>=int(name[-1]) else g
    if name.startswith('s'):
        # Most significant bit decides question 2. 0 = first direction, 1 = its opposite.
        return SWAP[h[0][0]] if int(name[1:])>>(5-len(h))&1 else h[0][0]
    if name in ('learn','clock'):
        z=features(h,node,prop); tree=models[name]
        j=0
        while tree['feature'][j]>=0:
            idx=tree['feature'][j]
            j=tree['left'][j] if z[idx]<=tree['threshold'][j] else tree['right'][j]
        gain=tree['value'][j]
        return SWAP[last] if gain>0 else last if gain<0 else g
    if name=='alpha':return alpha.decide(initial,h,L,H,n)
    if name=='alpha_free':return alpha_free(initial,h,L,H,n)
    if name=='beta_cap3' and streak(h)>=3:return SWAP[last]
    if name in ('beta','beta_cap3'):return beta.decide(initial,h,L,H,n)
    raise ValueError(name)

def start(truth,first,pool):
    size,V=stock()
    node=(0,0,(1<<size)-1,pool)
    init=[]
    for x in first:
        bit=(truth>>x)&1
        init.append((x,bit))
        node=update(node,x,bit,pool)
        if node is None: return None,()
    return node,tuple(init)

def update(node,x,b,pool):
    o,z,left,_=node
    if (z&src.UP[x] if b else o&src.DOWN[x]):
        return None
    v=stock()[1][x]
    return o|(b<<x), z|((1-b)<<x),left&(v if b else ~v),pool

def trace(history):
    return '|'.join('%s%03d.%d'%e for e in history)

def play(truth,first,pool,policies,models=None,training=False):
    root,initial=start(truth,first,pool)
    if root is None:return True,{},[],None
    states={}
    moves={}
    lessons=[]
    def propose(node,strict=False):
        key=(node[0],node[1],strict)
        if key not in states: states[key]=proposals(node[3],*node[:3],strict)
        return states[key]
    def move(node,h,d,p):
        x=p[int(d=='H')][0]
        key=(node[0],node[1],x)
        if key not in moves:
            rest=node[3]
            assert x in rest
            b=truth>>x&1
            moves[key]=update(node,x,b,tuple(q for q in rest if q!=x)), b
        new,b=moves[key]
        return new,h+((d,x,b),)
    def rollout(node,h,forced):
        node,h=move(node,h,forced,propose(node))
        while node and len(h)<6:
            p=propose(node)
            node,h=move(node,h,p[3],p)
        return int(node is None)
    scores={}
    fork=None
    for policy in policies:
        node=root
        h=()
        strict=policy.startswith('strict_')
        name=policy.removeprefix('strict_')
        while node and len(h)<6:
            p=propose(node,strict)
            if training and h and name=='free' and not strict:
                d=h[-1][0]
                u=rollout(node,h,d)
                w=rollout(node,h,SWAP[d])
                lessons.append(features(h,node,p)+[u,w,w-u])
            d=decide(name,initial,h,node,p,models)
            assert d in ('L','H')
            if name=='cap3' and not strict and fork is None and d!=p[3]:
                a,b=p[int(p[3]=='H')],p[int(d=='H')]
                fork=(len(h)+1,a[0]!=b[0],a[1],b[1],p[2])
            node,h=move(node,h,d,p)
        scores[policy]=(int(node is None),h)
        if not node:
            xs=initial+tuple((x,b) for d,x,b in h)
            x,b=xs[-1]
            assert any((b and not r and x&q==x) or (not b and r and x&q==q) for q,r in xs[:-1])
    return False,scores,lessons,fork
