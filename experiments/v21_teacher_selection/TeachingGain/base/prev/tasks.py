"""EE v0.5 example selection with AK v0.8 interventions. No test-dependent queries."""
from itertools import combinations, product
import numpy as np
from upstream import gate_audit as ee
from upstream.circuits import R

def data():
    near = np.unique(np.array(R,dtype=np.int8)[:,:32],axis=0)
    far=set()
    pairs=list(combinations(range(4),2))
    bits=list(product(range(2),repeat=4))
    for first,second in product(pairs,repeat=2):
        if first==second: continue
        rows=[int(''.join(str(x[k]) for k in first+second),2) for x in bits]
        # EE's THREE is the 16-row truth table of C(A(a,b),B(c,d)).
        for q,c in product(('0001','0111'),repeat=2):
            p='0110'
            neg=lambda s:s.translate(str.maketrans('01','10'))
            y,a,b=[ee.THREE[left,right,c] for left,right in [(p,q),(neg(p),q),(p,neg(q))]]
            far.add(tuple(int(y[i]) for i in rows)+tuple(int(y[i]!=a[i] or y[i]!=b[i]) for i in rows))
    far=np.array(sorted(far),dtype=np.int8)
    assert len(near)==264 and set(map(tuple,near)).isdisjoint(map(tuple,far))
    folds=np.random.default_rng(531).permutation(len(near))%4
    return near,far,folds

def layout(train,rng):
    """Generalize EE select_third. Sum separation gain over all prefix groups.
    Offer four random unused probes per step; tie breaks follow offer order.
    The common layout is computed before seeing any individual test problem.
    """
    group=np.zeros(len(train),dtype=int)
    free=list(range(32))
    order=[]
    for _ in range(16):
        opts=rng.choice(free,size=4,replace=False)
        sizes=np.bincount(group)
        ones=np.array([np.bincount(group,weights=train[:,q]) for q in opts])
        gain=(2*ones*(sizes-ones)).sum(axis=1)
        q=int(opts[gain.argmax()])
        group=np.unique(2*group+train[:,q],return_inverse=True)[1].ravel()
        free.remove(q)
        order.append(q)
    return np.array(order)

def make_inputs(table,order):
    """Read only observed question values. No reference to hidden labels is retained."""
    assert len(order)==len(set(order))==16
    return table[:,order].copy()

def hidden_cols(order):
    return np.setdiff1d(np.arange(32),order)
