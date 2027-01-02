"""Check 57 blocks for base 12, multiplier 10. The first position fixes all colors.
Usage: python3 judge.py groups.txt; no argument checks the 185-digit baseline.
"""
from pathlib import Path
import json
import sys
from balance import example
from strips import family

def indices(bits):
    while bits:
        bit=bits & -bits
        yield bit.bit_length()-1
        bits ^= bit

def alternate(P,b=12):
    m=len(P)
    items=[(r,g) for r,row in enumerate(P) for g in row]
    n=len(items)
    cover=[0]*(n+b*m)
    candidates=[]
    masks=[]
    for i,(r,g) in enumerate(items):
        for c in ([r] if 0 in g else range(m)):
            mask=(1<<i) | sum(1<<(n+m*p+c) for p in g)
            for a in indices(mask): cover[a] |= 1<<len(masks)
            candidates.append((i,c))
            masks.append(mask)
    forbid=[]
    for mask in masks:
        bad=0
        for a in indices(mask): bad |= cover[a]
        forbid.append(bad)
    original=[r for r,g in items]
    cols=original.copy()
    def solve(rem,active):
        if not rem: return cols.copy() if cols!=original else None
        best=m+1
        for a in indices(rem):
            choices=cover[a]&active
            if not choices:return None
            if choices.bit_count()<best:
                best=choices.bit_count()
                chosen=choices
                if best==1:break
        for j in indices(chosen):
            i,c=candidates[j]
            cols[i]=c
            y=solve(rem^masks[j],active&~forbid[j])
            if y is not None:return y
        return None
    names=solve((1<<len(cover))-1,(1<<len(masks))-1)
    if names is None:return None
    for p in range(b):
        seen=[c for c,(r,g) in zip(names,items) if p in g]
        assert sorted(seen)==list(range(m))
        if p==0:assert seen==list(range(m))
    assert names!=original
    return [names[sum(map(len,P[:i])):sum(map(len,P[:i+1]))] for i in range(m)]

def judge(P):
    if len(P)!=10 or any(not g for row in P for g in row) or any(
        sorted(sum(row,[]))!=list(range(12)) for row in P):
        raise ValueError('Expected 10 partitions of 0123456789AB')
    n=sum(map(len,P))
    if n not in (56,57):raise ValueError('Expected 56 or 57 blocks')
    other=alternate(P)
    if other is not None:return dict(blocks=n,unique=False,other_names_by_row=other)
    if n==57:assert sorted(map(len,P))==[5]*3+[6]*7
    if n==56 and sorted(map(len,P)) not in ([5]*4+[6]*6,[4,5,5]+[6]*7):
        return dict(blocks=n,unique=True,construction='outside the baseline profiles')
    w,y=example(12,P,True)
    show=lambda a:''.join('0123456789AB'[i] for i in reversed(a))
    assert len(w)==241-n
    return dict(blocks=n,unique=True,length=len(w),input_msd=show(w),answer_msd=show(y))

if __name__=='__main__':
    if len(sys.argv)>1:
        P=[[[int(x,12) for x in g] for g in row.split()]
           for row in Path(sys.argv[1]).read_text().splitlines() if row.strip()]
    else:P=family(12,10)
    print(json.dumps(judge(P),indent=2))
