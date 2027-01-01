"""Opposite-side pruning after periodic_pair.py. Python 3.10+."""
from periodic_pair import extend

def words(q):
    # All nonempty periodic firing sets, generated from gaps of lengths 2,3.
    def rec(w):
        if len(w)==q:
            for i in range(q):yield w[i:]+w[:i]
        elif len(w)<q:
            yield from rec(w+'10')
            yield from rec(w+'100')
    return {int(x,2) for x in rec('')}

def audit(q,cap=500,depth=16):
    W=words(q); full=(1<<q)-1
    def rot(x,k):
        return ((x<<k)|(x>>(q-k)))&full
    def fmt(x):return tuple(map(int,format(x,f'0{q}b')))
    undecided=set()
    for x in W:
        if any(rot(x,k)<x for k in range(1,q)):continue
        for m in {l&x for l in W}:
            if extend(fmt(m),fmt(x),depth,cap)[1]=='open':
                undecided.update((rot(m,k),rot(x,k)) for k in range(q))
    O={(l,x) for l in W for x in W if (l&x,x) in undecided}
    B={(l,x) for l in W for x in W}
    while True:
        ext={(x,l&x) for x,l in B}
        C={(l,x) for l,x in B if (l,x) in O or (x,x&(l^~rot(x,2))) in ext}
        if B==C:break
        B=C
    rev={(x,l) for l,x in B}
    print(q,cap,depth,len(W),len(O),len(B),len(O&rev),len(B&rev),flush=True)
    return len(O&rev)
if __name__=='__main__':
    print('q cap depth words open left reverse_open both')
    for q,cap,depth in [(12,64,6),(13,500,16),(15,64,6),(19,3000,45)]:
        if audit(q,cap,depth)!=0:raise RuntimeError('pruning failed')
