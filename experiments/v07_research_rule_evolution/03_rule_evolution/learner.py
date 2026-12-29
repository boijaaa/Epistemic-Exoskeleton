"""Learner interface is a stream of anonymous integer tuples followed by a Boolean outcome.
No access to the problem generator, task semantics, branch markers or audit rules.
"""
import itertools,operator,functools
import numpy as np
from functools import reduce

OPS=(operator.ne,operator.eq,operator.lt,operator.gt)
NAMES=('!=','==','<','>')
def grammar(width):
    return [(i,j,k) for i,j in itertools.combinations(range(width),2) for k in range(4)]
def warn(state,x):
    return int(any(OPS[k](x[i],x[j]) for i,j,k in state))
def pack(arr):
    return int.from_bytes(np.packbits(arr,bitorder='little').tobytes(),'little')

class Inducer:
    def __init__(self,unit_cost=2,restart=12):
        self.cost=unit_cost
        self.restart=restart
        self.programs=[]
        self.cover=[]
        self.y=0
        self.ends=[0]
        self.opt=[(0,())]
        self.fixed=()
        self.keep=()
        self.plain=()
        self.recent=()
        self.new=()
        self.current=()
        self.fit_cache={}
    def decode(self,ids):return tuple(self.programs[j] for j in ids)
    def policies(self):
        return {'segment':self.decode(self.current),'append':self.decode(self.keep),
                'all_history':self.decode(self.plain),'last_two':self.decode(self.recent),
                'frozen':self.decode(self.fixed),'pass':()}
    def learn(self,X,labels):
        assert len(X)==len(labels) and len(X)>0
        a=np.asarray(X,dtype=np.int32).T
        if not self.programs:
            self.programs=grammar(len(a))
            self.cover=[0]*len(self.programs)
        offset=self.ends[-1]
        u,v=np.triu_indices(len(a),1)
        part=np.stack([op(a[u],a[v]) for op in OPS],axis=1).reshape(len(self.programs),-1)
        for j,b in enumerate(np.packbits(part,axis=1,bitorder='little')):
            self.cover[j]|=int.from_bytes(b.tobytes(),'little')<<offset
        self.y|=pack(labels)<<offset
        end=offset+len(X)
        self.ends.append(end)
        t=len(self.ends)-1
        # Compare one history to every possible last change point. No future feedback is stored.
        candidates=[]
        for s in range(t):
            loss,active=self.fit(s,t)
            prior,cuts=self.opt[s]
            candidates.append((prior+loss+self.restart*int(s>0),len(cuts),s,active))
        best,_,s,self.current=min(candidates)
        self.opt.append((best,self.opt[s][1]+(s,)))
        self.plain=self.fit(0,t)[1]
        self.recent=self.fit(max(t-2,0),t)[1]
        if t==1:self.fixed=self.plain
        # Same recent segment as adaptive, but previously selected clauses cannot be dropped.
        self.keep=self.fit(s,t,self.keep)[1]
    def fit(self,s,t,pinned=()):
        if not pinned and (s,t) in self.fit_cache:return self.fit_cache[s,t]
        mask=(1<<self.ends[t])-(1<<self.ends[s])
        selected=list(pinned)
        remaining=mask
        for j in selected:remaining &= ~self.cover[j]
        # Greedily add clauses if and only if their training error reduction pays for their cost.
        while True:
            good=remaining&self.y
            bad=remaining^good
            gain=self.cost
            if good.bit_count()<=gain:break
            winner=None
            for j,cov in enumerate(self.cover):
                g=(cov&good).bit_count()-(cov&bad).bit_count()
                if g>gain:gain,winner=g,j
            if winner is None:break
            selected.append(winner)
            remaining&=~self.cover[winner]
        missed=(remaining&self.y).bit_count()
        extra=((mask^remaining)&~self.y).bit_count()
        result=(missed+extra+self.cost*len(selected),tuple(selected))
        if not pinned:self.fit_cache[s,t]=result
        return result
