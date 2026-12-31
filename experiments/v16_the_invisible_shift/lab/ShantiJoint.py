"""Inspect the fixed Shanti-Return circuit family, Python 3.10+, standard library.

python -B ShantiJoint.py [path/to/circuits.csv]
Each site is a 4-bit input. A site observation is a pair (normal output,
whether some single internal flip changes the output). All subsets of k
sites are tested. Their witnessing circuits are allowed to differ.
"""
import csv
import itertools as it
from pathlib import Path
import sys

def circuits():
    # Truth vectors for 0000,0001,...,1111 are stored least significant bit first.
    x=tuple(sum(((v>>i)&1)<<v for v in range(16)) for i in (3,2,1,0))
    for a,b in it.combinations(x,2):
        for u,v in it.combinations(range(5),2):
            for f,g,h in it.product((int.__and__,int.__or__),repeat=3):
                def gate(first,second):
                    m=f(a,b)^first
                    t=x+(m,)
                    return h(m,g(t[u],t[v])^second)
                y=gate(0,0)
                yield y, (y^gate(65535,0))|(y^gate(0,65535))

def display(x):return f'{x:016b}'[::-1]
def sites(q):return tuple(i for i in range(16) if q>>i&1)
def encode(pair):return pair[0]|(pair[1]<<16)
def inspect(ts):
    a,b=map(set,zip(*ts))
    good=set(map(encode,ts))
    candidates=set(map(encode,it.product(a,b)))
    print('circuits, outputs, interventions, pairs, attainable',len(ts),len(a),len(b),len(candidates),len(good))
    survivors=candidates-good
    print('k  remaining  unattainable  newly_excluded')
    hardest=None
    for k in range(1,17):
        prev=len(survivors)
        for cols in it.combinations(range(16),k):
            mask=sum(65537<<i for i in cols)
            allowed={t&mask for t in good}
            bad={t for t in survivors if t&mask not in allowed}
            if bad and (not hardest or k>len(hardest[0])):
                hardest=cols,min(bad)
            survivors.difference_update(bad)
        print(k,len(good)+len(survivors),len(survivors),prev-len(survivors))
        if not survivors:break
    assert not survivors and hardest
    cols,t=hardest
    print('example',display(t&65535),display(t>>16))
    print('incompatible inputs',*[f'{i:04b}' for i in cols])
    # Recheck the specific obstruction by direct string comparisons.
    def matching(choice):
        return [j for j,(x,y) in enumerate(ts) if all(((x>>i)&1,(y>>i)&1)==((t>>i)&1,(t>>(16+i))&1) for i in choice)]
    assert not matching(cols)
    assert all(matching(c) for c in it.combinations(range(16),k-1))
    for i in cols:
        matches=matching(tuple(z for z in cols if i!=z))
        print('omit',f'{i:04b}','circuit_id',matches[0],'choices',len(matches))
    return k
if __name__=='__main__':
    ts=list(circuits())
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open(encoding='utf-8',newline='') as f:
            tab=list(csv.DictReader(f))
        assert [(int(r['circuit_id']),r['output_lsb0'],r['intervention_lsb0']) for r in tab]==[(i,display(x),display(y)) for i,(x,y) in enumerate(ts)]
        print('circuits.csv matches all rows')
    print('least sufficient k for all subsets',inspect(ts))
