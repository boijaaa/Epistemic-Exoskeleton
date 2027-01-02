from pathlib import Path
from collections import Counter
from itertools import combinations
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'cover'))
from witness import parse, two, minimal

def covers(R):
    # Search all pairs that are inclusion-minimal covers.
    if not R: return [()]
    common=R[0].intersection(*R[1:])
    if common: return [(a,) for a in sorted(common,key=lambda b:(len(b),b))]
    cs=set()
    for b in sorted(R[0]):
        rest=[r for r in R if b not in r]
        for a in rest[0].intersection(*rest[1:]):
            cs.add(tuple(sorted([a,b],key=lambda a:(len(a),a))))
    return sorted(cs,key=lambda p:(len(p[1]),len(p[0]),p))

def main():
    assert __debug__
    H=[]
    for name in ('baseline','new'):
        s=(here.parent/'closure'/(name+'.txt')).read_text().strip().split('\n\n')
        for sys in s:
            h=[r.split() for r in sys.splitlines()[1:]]
            assert len(h)==7 and all(len(r)==6 and ''.join(sorted(''.join(r)))=='0123456789AB' for r in h)
            H.append(h)
    data=(here/'rows.txt').read_text().split('#')[1:]
    assert len(data)==len(H)==4571
    W=Counter(); size=Counter(); total=Counter(); seen=Counter()
    sums=Counter()
    out=['id\tPM\tsurvivors_after_pair_filter\tadmissible\tminimum_cover\tB\tC']
    for i,(chunk,h) in enumerate(zip(data,H),1):
        head,*lines=chunk.splitlines()
        j,n=map(int,head.split())
        assert i==j
        pm=sum(all(len(x)==2 for x in r) for r in h)
        R=list(map(parse,lines))
        assert len(set(R))==len(R)<=n
        assert not any(r.intersection(a) for r in R for a in h)
        if two(R) is None:
            print(i,minimal(R))
            raise ValueError('counterexample')
        C=covers(R)
        # A stronger diagnostic than tau <= 2. Search for disjoint
        # one- or two-point blocks of a minimum cover.
        pair=next(q for q in C if all(len(b)<=2 for b in q)
                  and (len(q)<2 or set(q[0]).isdisjoint(q[1])))
        families=[[r for r in R if b in r] for b in pair]
        assert sum(map(len,families))==len(R)
        for F in families:
            common=F[0].intersection(*F[1:])
            assert min(map(len,common))<=2
            sums['classes']+=1
            sums['classes with '+str(len(common))+' common blocks']+=1
        if len(pair)==2:
            assert all(r.isdisjoint(s) for r in families[0] for s in families[1])
            sums['pairs not sharing a block']+=len(families[0])*len(families[1])
        for F in families:
            sums['pairs sharing a block']+=len(F)*(len(F)-1)//2
        assert all(set(pair).intersection(r) for r in R)
        k=len(pair)
        out.append('\t'.join(map(str,[i,pm,n,len(R),k,*pair,*(['-']*(2-k))])))
        W[pm,k]+=1; size[tuple(map(len,pair))]+=1; total[pm]+=len(R)
        sums['systems']+=1
        sums['all rows after pair filter']+=n
        sums['admissible rows']+=len(R)
        sums['max rows']=max(sums['max rows'],len(R))
        seen[k]+=1
    print('PM | tau=0 | 1 | 2 | systems | extensions')
    for m in sorted(total):
        u=[W[m,j] for j in range(3)]
        print(m,*u,sum(u),total[m])
    print('total',*(seen[j] for j in range(3)),sum(seen.values()),sum(total.values()))
    print('sizes of selected blocks',sorted(size.items()))
    for key,val in sorted(sums.items()):print(key,val)
    return '\n'.join(out)+'\n'
if __name__=='__main__':
    s=main()
    if sys.argv[1:]==['--write']: (here/'certificates.tsv').write_text(s)
    else: assert (here/'certificates.tsv').read_text()==s
