"""Transfer.readLength on the quotient by slot labels for 2 <= m <= b.
Small instances only. No heuristics. The running time can be exponential.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations
import sys

def evaluate(b,m,U):
    if not 2<=m<=b or U<0:raise ValueError((b,m,U))
    n=m*b
    target=[(m*p+r)//b for r in range(m) for p in range(b)]
    first=tuple(range(2*n))
    width=b*U+1
    radix=1<<width
    @lru_cache(None)
    def accept(anchor,f):
        # Every incoming slot must already meet an outgoing slot.
        if not set(f[:n])<=set(f[n:]): return False
        a={}
        actual=tuple(range(m))
        for r in actual:a[f[n+r*b+anchor]]=r
        def different(cols,changed):
            if not cols:return changed
            j=max(cols,key=lambda j:sum(f[n+r*b+j] in a for r in actual))
            ids=[f[n+r*b+j] for r in actual]
            missing=[r for r in actual if ids[r] not in a]
            available=set(actual)-{a[i] for i in ids if i in a}
            if len(missing)!=len(available):return False
            for perm in permutations(available):
                for r,v in zip(missing,perm):a[ids[r]]=v
                if different(cols-{j},changed or tuple(missing)!=perm):return True
                for r in missing:del a[ids[r]]
            return False
        return not different(set(range(b))-{anchor},False)
    def step(x,p):
        if x is None:return (p,p,first)
        anchor,t,f=x
        u=target[t]*b+p
        small,big=sorted((f[t],f[n+u]))
        if small!=big:f=tuple(small if i==big else i for i in f)
        return anchor,u,f
    current=Counter({None:1})
    hits={}
    s=0
    for age in range(U+1):
        later=Counter()
        for x,num in current.items():
            if x is not None and accept(x[0],x[2]):
                hits[age]=hits.get(age,0)+num
            elif age<U:
                for p in range(b):later[step(x,p)]+=num
            else:later[x]+=num
        s=s*radix+hits.get(age,0)
        current=later
    assert sum(current.values())+sum(count*b**(U-i) for i,count in hits.items())==b**U
    accept.cache_clear()
    if not s: return None, None, {}
    top=s.bit_length()-1
    length=U-top//width
    assert length==min(hits)
    return length,top,hits

if __name__=='__main__':
    tests=[tuple(map(int,sys.argv[1:]))] if len(sys.argv)>1 else [(2,2,5),(2,2,18),(3,2,9),(3,3,14)]
    for row in tests:
        length,top,hits=evaluate(*row)
        print('b, m, U =',row,'length =',length,'log2 floor =',top,'first-accept counts =',hits,flush=True)
        if row==(2,2,18):assert (length,top)==(6,447)
        if row==(3,2,9):assert length==9
