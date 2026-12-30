"""Exhaustively test binary cyclic observations up to 8 cells."""
from pathlib import Path
from itertools import product
from collections import Counter
import csv
def local(w):
    return tuple(int(w[i-1]+w[i]+w[(i+1)%len(w)],2) for i in range(len(w)))
def coverage(w):
    idx=local(w)
    obs={tuple(r>>j&1 for j in idx) for r in range(256)}
    assert len(obs)==2**len(set(idx))
    return len(obs)
def canonical(w):return min(w[i:]+w[:i] for i in range(len(w)))
def recur(rule,n=257,k=512):
    w='0'*(n//2)+'1'+'0'*(n//2)
    appeared=set();states=[]
    for _ in range(k):
        idx=local(w)
        appeared.update(idx)
        w=''.join(str(rule>>j&1) for j in idx)
        states.append(w)
    return states,appeared
if __name__=='__main__':
    with open('rings.csv','w',newline='') as f:
        table=csv.writer(f);table.writerow(['n','word','neighborhoods','distinct_responses','rotation'])
        for n in range(1,9):
            freq=Counter();wins=[]
            for v in product('01',repeat=n):
                w=''.join(v)
                m=coverage(w);freq[m]+=1
                if m==256:wins.append(w)
                table.writerow([n,w,' '.join(format(x,'03b') for x in local(w)),m,canonical(w)])
            print(n,max(freq),len(wins),sorted(set(map(canonical,wins))))
    assert len(wins)==16
    a,U=recur(222);b,V=recur(254)
    print("222=254:",a==b, "total ones",sum(w.count('1') for w in a),"missing",sorted(set(range(8))-U))
    assert a==b and 5 not in U
    print('disagreement',[(format(j,'03b'),222>>j&1,254>>j&1) for j in range(8) if (222^254)>>j&1])
    def test(rule):
        w='0'*128+'11'+'0'*127
        obs=[]
        for j in range(128):
            if j<3:obs.append(w[131-[7,8,5][j]:131])
            w=''.join(str(rule>>k&1) for k in local(w))
        return obs,w.count('1')
    obs=['0000110','00001111','11111']
    results={r:ans for r in range(256) for o,ans in [test(r)] if o==obs}
    print("Adjacent pair, three windows, step 128:",results)
    assert list(results)==[218,222,250,254]
    assert [r for r,v in results.items() if v==257]==[250,254]
