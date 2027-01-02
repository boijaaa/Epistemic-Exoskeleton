# From boijaaa/Epistemic-Exoskeleton, v0.15 visible.py
from collections import defaultdict
def certify(b,m,w,y,count_names=True):
    """Recover all constraints from the visible word and output only.
    Primary columns: one variable per block, plus one (digit, name) per occurrence.
    A candidate row chooses a name for one block. Count exact covers modulo renaming.
    """
    scenes=list(zip(w,y))
    assert all(0<=d<b for d in w+y)
    S=set(scenes)
    assert S==set(scenes[:-1]) and len(S)==b*m
    assert all(sum(d==p for d,_ in S)==m for p in range(b))
    parent={x:x for x in S}
    def find(x):
        while x!=parent[x]:
            x=parent[x]
        return x
    nxt={}
    for x,z in zip(scenes,scenes[1:]):
        parent[find(z)]=find(nxt.setdefault(x,z))
    blocks=defaultdict(set)
    for d,o in sorted(S):
        a=blocks[find((d,o))]
        assert d not in a
        a.add(d)
    groups=list(blocks.values())
    assert len(groups)==1+2*b*m-len(w)
    if not count_names: return sorted(tuple(sorted(g)) for g in groups)
    n=len(groups)
    anchor=0
    cover=[0]*(n+b*m)
    rows=[]
    for i,g in enumerate(groups):
        choices=range(m)
        if 0 in g:
            choices=[anchor];anchor+=1
        for c in choices:
            j=len(rows)
            bits=1<<i
            cover[i]|=1<<j
            for d in g:
                t=n+d*m+c;cover[t]|=1<<j;bits|=1<<t
            rows.append(bits)
    assert anchor==m
    def indices(bits):
        while bits:
            low=bits&-bits
            yield low.bit_length()-1
            bits-=low
    conflict=[]
    for a in rows:
        q=0
        for j in indices(a):q|=cover[j]
        conflict.append(q)
    def count(rem,available):
        if not rem:return 1
        best=m+1
        for i in indices(rem):
            p=available&cover[i];s=p.bit_count()
            if s<best:
                if not s:return 0
                best=s;options=p
                if s==1:break
        total=0
        for j in indices(options):
            total+=count(rem^rows[j],available&~conflict[j])
            if total>=2:break
        return total
    return count((1<<len(cover))-1,(1<<len(rows))-1)


def output(b,m,w):
    r=0
    y=[]
    for p in w:
        r,q=divmod(m*p+r,b)
        y.append(q)
    return y


