"""Exact transfer experiment for ambiguous gate-symbol meanings. Python >=3.10, standard library only."""
from itertools import permutations, combinations, product
from functools import lru_cache
from pathlib import Path
from math import comb
import csv, json
BASE=Path(__file__).resolve().parent
# Masks, in little-endian order of inputs 00,01,10,11.
G=(6,14,7,8,9,1)
NAMES=('XOR','OR','NAND','AND','XNOR','NOR')
LABELS="PQRSTU"
PAIRS=list(permutations(range(6),2))
TRIPLES=list(permutations(range(6),3))
def value(g,x,y):
    return (g >> (2*x + y)) & 1
def truth2(g,h):
    return sum(value(h,value(g,a,b),c)<<i for i,(a,b,c) in enumerate(product(range(2),repeat=3)))
def truth3(g,h,t):
    return sum(value(t,value(g,a,b),value(h,c,d))<<i for i,(a,b,c,d) in enumerate(product(range(2),repeat=4)))
T2={(i,j):truth2(G[i],G[j]) for i,j in product(range(6),repeat=2)}
T3={(i,j,k):truth3(G[i],G[j],G[k]) for i,j,k in product(range(6),repeat=3)}
def bits(n,width): return f"{n:0{width}b}"[::-1]
def label(pair): return ''.join(LABELS[k] for k in pair)
def matches(seq,truth):
    b=bytearray((len(seq)+7)//8)
    for i,x in enumerate(seq):
        if x==truth:b[i>>3]|=1<<(i&7)
    return int.from_bytes(b,'little')
class Experiment:
    def __init__(self,distinct):
        self.space=list(permutations(range(6)) if distinct else product(range(6),repeat=6))
        self.all=(1<<len(self.space))-1
        self.target=1<<self.space.index(tuple(range(6)))
        self.gate=[matches([p[i] for p in self.space],i) for i in range(6)]
        self.table=[];self.rows=[]
        for i,j in PAIRS:
            y=T2[i,j];vals=[T2[p[i],p[j]] for p in self.space]
            self.table.append(matches(vals,y))
            if distinct:self.rows.append([matches([(x>>r)&1 for x in vals],(y>>r)&1) for r in range(8)])
        self.new=[matches([T3[p[i],p[j],p[k]] for p in self.space],T3[i,j,k]) for i,j,k in TRIPLES]
        self.measure=lru_cache(maxsize=4000)(self._measure)
    def _measure(self,m):
        # True mapping is guaranteed to survive. All survivors agree iff none is outside the true-answer mask.
        assert m&self.target
        a=sum((m&x)==m for x in self.gate)
        b=sum((m&x)==m for x in self.new)
        c=sum((m&x)==m for x in self.table)
        n=m.bit_count()
        return n,a,b,c
    def survivor(self,s,mode='full'):
        m=self.all
        for q in s:
            m &= self.table[q]
            if mode=='trace':m &= self.gate[PAIRS[q][0]]
        return m
class Counts:
    def __init__(self):
        self.n=self.uniq=self.a=self.b=self.hit=self.c=0
        self.amb_a=self.amb_b=self.amb_hit=self.amb_n=0
    def count(self,meas,k,full=True):
        n,a,b,c=meas
        self.n+=1;self.uniq+=n==1;self.a+=a;self.b+=b;self.hit+=b>=96
        if full:
            assert c>=k
            self.c+=c-k
        if n!=1:
            self.amb_n+=1;self.amb_a+=a;self.amb_b+=b;self.amb_hit+=b>=96
    def result(self,prior,mode,k,width):
        n=self.n;d=self.amb_n
        assert d+self.uniq==n
        return dict(prior=prior,evidence=mode,k=k,width=width,sets=n,
            unique_sets=self.uniq,unique=self.uniq/n,
            step_fixed=self.a/(6*n),new_table_fixed=self.b/(120*n),
            sets_ge80=self.hit,ge80=self.hit/n,
            heldout_pairs_fixed=self.c/((30-k)*n) if mode!='row' else '',
            unresolved_sets=d,step_when_unresolved=self.amb_a/(6*d) if d else '',
            table_when_unresolved=self.amb_b/(120*d) if d else '',ge80_when_unresolved=self.amb_hit/d if d else '')
WIDTH=[len(set(x for ix in s for x in PAIRS[ix])) for s in combinations(range(30),3)]
def run():
    results=[]; detailed=[]
    for name in ('permutation','independent'):
        exp=Experiment(name=='permutation')
        for mode in ('full','trace','row'):
            if mode=='row' and name!='permutation':continue
            for k in (range(7) if name=='permutation' and mode=='full' else [3]):
                groups={w:Counts() for w in ['all',3,4,5,6]}
                for idx,s in enumerate(combinations(range(30),k)):
                    w=WIDTH[idx] if k==3 else 0
                    if mode=='row':
                        if w!=6:continue
                        for r in product(range(8),repeat=3):
                            m=exp.rows[s[0]][r[0]]&exp.rows[s[1]][r[1]]&exp.rows[s[2]][r[2]]
                            groups[6].count(exp.measure(m),k,False)
                        continue
                    m=exp.survivor(s,mode)
                    z=exp.measure(m)
                    groups['all'].count(z,k)
                    if k==3:
                        groups[w].count(z,k)
                        if name=='permutation' and mode=='full':
                            n,a,b,c=z
                            detailed.append(dict(examples=' '.join(label(PAIRS[q]) for q in s),width=w,
                               survivors=n,fixed_gates=a,fixed_new_tables=b,fixed_unseen_pairs=c-k))
                if mode=='row':assert groups[6].n==120*8**3
                else: assert groups['all'].n==comb(30,k)
                for w,g in groups.items():
                    if g.n:results.append(g.result(name,mode,k,w))
                print(name,mode,k,results[-1],flush=True)
        exp.measure.cache_clear()
    for fname,data in [('summary',results),('three_examples',detailed)]:
        with (BASE/(fname+'.csv')).open('w',encoding='utf-8',newline='') as f:
            writer=csv.DictWriter(f,fieldnames=data[0]);writer.writeheader();writer.writerows(data)
    (BASE/'stimuli.json').write_text(json.dumps({'symbols':dict(zip(LABELS,NAMES)),
        'study':{label(k):bits(T2[k],8) for k in PAIRS},'test':{label(k):bits(T3[k],16) for k in TRIPLES}},indent=2)+'\n')
if __name__=='__main__':run()
