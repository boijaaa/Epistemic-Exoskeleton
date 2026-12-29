"""Learn from realized decisions only. Python 3.10+. See README.md for protocol."""
import random, json, csv
from collections import Counter,defaultdict
from statistics import mean,median
from functools import lru_cache
from learn import (root,check,World,worlds,rows,rank,A,XOR,fit,options,update,
                   predict,dictionary,START,H,anchors,pool,evaluate)
from dataclasses import dataclass
out=root/'output'
tree=json.loads((root/'results/policies.json').read_text())['learned']['tree']
cost=.025
@dataclass(frozen=True)
class Step:
    n:int
    gates:int
    t:str
    spent:int
    pred:int
    expr:str
    mask:int
    def key(self,features):
        if features=='count':return self.n
        if features=='flat':return 1
        if features=='rich':return self.n,self.gates
        if features=='full':return self.n,self.gates,self.t,self.spent
        raise ValueError(features)
@dataclass
class Case:
    num:int
    part:str
    target:int
    name:str
    path:list
    trace:list
    suffix:list
    probe_pool:tuple
    diff:list
    def right(self,k):return self.path[k].pred==self.target
def build(num,part,truth,name):
    w=World('',truth)
    old=evaluate('learned',w,tree)
    check(old['decision']=='answer')
    trace=json.loads(old['trace'])
    state=START
    used=set(anchors)
    for a,q,y,b,e in trace:
        if isinstance(q,int):used.add(q)
        state=update(state,a,q,y)
    path=[];suffix=[]
    while True:
        p=predict(state)
        check(p is not None)
        t,seen=state
        s=fit(t,seen)
        path.append(Step(s.bit_count(),p[2],t,len(trace)+len(suffix),p[0],p[1],s))
        opts=options(state)
        if 'split' not in opts or path[-1].spent>=H:break
        q=opts['split']
        used.add(q)
        y=w.observe(q,path[-1].spent,False)
        suffix.append([q,y])
        state=update(state,'split',q,y)
    check(path[-1].n==1 and path[0].expr==old['expression'])
    check(path[-1].expr==evaluate('continue',w,tree)['expression'])
    # Future evaluations use the same points for every possible stopping time.
    # We cache all deterministic transitions, never updating the learner on untaken ones.
    legal=tuple(q for q in pool if q not in used)
    diff=[sum(1<<q for q in legal if (st.pred^truth)>>rows[q]&1) for st in path]
    return Case(num,part,truth,name,path,trace,suffix,legal,diff)
def setup():
    known=set(A+[XOR])
    new={w.end:w.kind for w in worlds('stress') if w.kind in ('A3','B2')}
    cases=[]
    for i,(v,name,g) in enumerate(dictionary('10')[0]):
        part='K' if v in known else new.get(v,'R')
        cases.append(build(i,part,v,name))
    check(Counter(c.part for c in cases)==dict(K=11,A3=18,B2=6,R=93))
    return cases
def choose(v):
    # Equal estimates retain the original decision to answer.
    return int(v[1]>v[0]+1e-12)
def run(c,Q,mode,features,alpha,randoms,probe,shift=0,eps=0,charge=cost):
    for k,st in enumerate(c.path):
        key=st.key(features)
        val=Q[key]
        more=k+1<len(c.path)
        a=choose(val) if more else 0
        if more and randoms[2*k]<eps:a=int(randoms[2*k+1]<.5)
        if a:
            nxt=c.path[k+1]
            v2=Q[nxt.key(features)]
            future=max(v2) if k+2<len(c.path) else v2[0]
            target=future-charge
        else:
            if mode=='none':target=0
            elif mode=='exact':target=1 if c.right(k) else -2
            elif mode=='passive':target=1 if not (probe&c.diff[k]) else -2
            else:raise ValueError(mode)
            target+=shift
        val[a]+=alpha*(target-val[a])
        if not a:return k
def decide(c,Q,features):
    for k,st in enumerate(c.path[:-1]):
        if not choose(Q.get(st.key(features),(0,0))):return k
    return len(c.suffix)
def scoring(cases,dec):
    wins=sum(c.right(k) for c,k in zip(cases,dec))
    gains=sum(c.right(k) and not c.right(0) for c,k in zip(cases,dec))
    losses=sum(not c.right(k) and c.right(0) for c,k in zip(cases,dec))
    return (len(cases),wins,gains,losses,sum(k>0 for k in dec),sum(dec),sum(k==len(c.suffix) for c,k in zip(cases,dec)))
def score_row(seq,d):
    return dict(zip(['n','correct','saved','spoiled','reopen','queries','to_end'],scoring(seq,d)))
def write(name,rows_):
    with (out/name).open('w',newline='',encoding='utf8') as f:
        wr=csv.DictWriter(f,fieldnames=list(rows_[0]),lineterminator='\n')
        wr.writeheader();wr.writerows(rows_)
def make_probe(c,rng,count):
    return sum(1<<q for q in rng.sample(c.probe_pool,count))
# Mixed training is preceded and followed by a stable regime, no context label to the learner.
def feed(seed,ks,mix,phases=(12,40,20)):
    order=random.Random(5000+seed)
    probes=random.Random(6000+seed)
    action=random.Random(7000+seed)
    for phase,seq,epochs in zip(('familiar','mixed','return'),(ks,mix,ks),phases):
        for epoch in range(1,epochs+1):
            batch=list(seq)
            order.shuffle(batch)
            for c in batch:
                yield phase,epoch,c,[action.random() for i in range(2*len(c.suffix))],probes.sample(c.probe_pool,16)
def main():
    out.mkdir(exist_ok=True)
    allc=setup()
    known=[c for c in allc if c.part=='K']
    test=[c for c in allc if c.part in ('A3','B2')]
    mix=[c for c in allc if c not in test]
    bytrace={str(c.trace):c for c in known}
    for c in test:
        twin=bytrace[str(c.trace)]
        check(c.path[0]==twin.path[0] and twin.right(0) and not c.right(0))
    catalog=[]
    for c in allc:
        catalog.append(dict(id=c.num,group=c.part,truth=hex(c.target),expression=c.name,matched_known=bytrace[str(c.trace)].num,
            prefix=json.dumps(c.trace),additional=json.dumps(c.suffix),
            n=json.dumps([s.n for s in c.path]),gates=json.dumps([s.gates for s in c.path]),
            candidates=json.dumps([s.expr for s in c.path]),prediction=json.dumps([hex(s.pred) for s in c.path]),
            future_disagreements=json.dumps([v.bit_count() for v in c.diff])))
    write('catalog.csv',catalog)
    # Setting, feedback, future points, observed features, reward offset, exploration, step size
    variants=[('none','none',0,'count',0,0,.1),('future8','passive',8,'count',0,0,.1),
      ('exact','exact',0,'count',0,0,.1),('future1','passive',1,'count',0,0,.1),
      ('future16','passive',16,'count',0,0,.1),('flat','passive',8,'flat',0,0,.1),
      ('rich','passive',8,'rich',0,0,.1),('shift','passive',8,'count',2,0,.1),
      ('shift_explore','passive',8,'count',2,.2,.1),('explore','passive',8,'count',0,.2,.1)]
    sets={'K':known,'T':test,'R':[c for c in mix if c.part=='R']}
    fixed=[]
    for group,seq in sets.items():
        for name,dec in [('stop',[0]*len(seq)),('always',[len(c.suffix) for c in seq])]:
            fixed.append(dict(group=group,policy=name,**score_row(seq,dec)))
    write('baseline.csv',fixed)
    records=[];curves=[];qrows=[];detailed=[];examples=[]
    for seed in range(32):
        qs={v[0]:defaultdict(lambda:[0.,0.]) for v in variants}
        last=None
        def monitor(phase,ep):
            for name,mode,b,feat,shift,eps,alpha in variants:
                if name=='future8':
                    for g in ['T','K']:
                        seq=sets[g]
                        d=[decide(c,qs[name],feat) for c in seq]
                        curves.append(dict(seed=seed,phase=phase,epoch=ep,group=g,**score_row(seq,d)))
                if ep!=dict(familiar=12,mixed=40,return_=20).get(phase,20):continue
                for g,seq in sets.items():
                    d=[decide(c,qs[name],feat) for c in seq]
                    records.append(dict(seed=seed,phase=phase,policy=name,group=g,**score_row(seq,d)))
                    if phase=='mixed' and name in ['future8','none','exact','explore']:
                        for c,k in zip(seq,d):
                            detailed.append(dict(seed=seed,policy=name,group=g,id=c.num,extra=k,correct=int(c.right(k))))
                for key,pair in sorted(qs[name].items()):
                    qrows.append(dict(seed=seed,phase=phase,policy=name,state=str(key),stop=pair[0],query=pair[1],action=choose(pair)))
        for phase,ep,c,ar,pr in feed(seed,known,mix):
            if last and last!=(phase,ep):monitor(*last)
            last=(phase,ep)
            masks={i:sum(1<<x for x in pr[:i]) for i in (0,1,8,16)}
            for name,mode,b,feat,shift,eps,alpha in variants:
                k=run(c,qs[name],mode,feat,alpha,ar,masks[b],shift,eps)
                if name=='future8' and seed==0:
                    examples.append(dict(phase=phase,epoch=ep,id=c.num,extra=k,future_points=' '.join(map(str,pr[:b])),
                        failed=int(bool(c.diff[k]&masks[b]))))
        monitor(*last)
    for fn,data in [('scores.csv',records),('curves.csv',curves),('qvalues.csv',qrows),('decisions.csv',detailed),('online_sample.csv',examples)]:
        write(fn,data)
    print(fixed)
    for phase in ('familiar','mixed','return'):
        for name,*rest in variants:
            if phase!='mixed' and name!='future8':continue
            vals=[]
            for g in ('T','K','R'):
                data=[r for r in records if (r['phase'],r['policy'],r['group'])==(phase,name,g)]
                success=[r['correct'] for r in data]
                vals.append([mean(success),min(success),max(success),mean(r['reopen'] for r in data),mean(r['queries'] for r in data)])
            print(phase,name,vals)
if __name__=='__main__':main()
