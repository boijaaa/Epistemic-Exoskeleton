"""Direct implementation of the learning experiment for audit, independent of NumPy and the engine."""
from pathlib import Path
from collections import Counter,defaultdict
import csv,random,itertools
ROOT=Path(__file__).resolve().parent
def load(f):
    with (ROOT/f).open(encoding='utf-8') as fp:return list(csv.DictReader(fp))
def target(op,w):
    a,b=w%256,w//256
    return dict(add=a+b,sub=a-b,neg=-a)[op]%256
def path(op,w,h):
    n=4 if op=='neg' else 8
    z=0
    for j in (range(8) if h<1<<n else reversed(range(8))):
        val=(w>>j)%2
        if n==8:val+=2*((w>>(8+j))%2)
        code=val+z*(n//2)
        z=(h>>code)&1
        yield j,code,z
def check(op,seed,mode,train,pool,tests):
    n=4 if op=='neg' else 8
    def trace(w):
        for j in range(1,9):
            a=w%(1<<j);b=(w//256)%(1<<j)
            yield int(dict(add=a+b>=1<<j,sub=a<b,neg=a>0)[op])
    def allowed(h):
        m={}
        for w in train:
            carried=list(trace(w))
            for j,c,u in path(op,w,h):
                bit=(target(op,w)>>j)&1
                if c in m and m[c]!=bit:return False
                m[c]=bit
                if mode=='worked' or (mode=='between' and j<7):
                    if u!=carried[j]:return False
        return True
    H=2*(1<<n)
    ties=random.Random(1037127+seed).sample(range(H),H)
    models=[h for h in range(H if mode=='answer' else H//2) if allowed(h)]
    h=min(models,key=ties.__getitem__)
    full={};cold={};trigger=0;t=0
    def feats(c):
        v=[(c>>i)%2 for i in range(2 if n==4 else 3)]
        return [1,*v,*[b for x,y in itertools.combinations(v,2) for b in (min(x,y),max(x,y))]]
    wts=[0]*len(feats(0))
    def predict(feat):
        return int(sum(x*y for x,y in zip(feat,wts))>0)
    for w in train:
        for j,c,_ in path(op,w,h):
            t+=1;bit=(target(op,w)>>j)&1
            full[c]=bit
            if not trigger and any((a&b)==a for a,x in full.items() for b,y in full.items() if x>y):trigger=t
            if trigger:cold[c]=bit
            z=feats(c);delta=bit-predict(z)
            wts=[min(12,max(-12,x+delta*y)) for x,y in zip(wts,z)]
    base={c:predict(feats(c)) for c in range(n)}
    tables={'joint':cold if trigger else base,'retained':full if trigger else base,'lookup':full}
    metrics=defaultdict(Counter)
    for i,w in enumerate(list(train)+list(pool)):
        walk=list(path(op,w,h))
        goal=target(op,w)
        for variant,table in tables.items():
            res=sum((table.get(c,0)<<j) for j,c,z in walk)
            m=metrics[variant]
            if i<len(train):
                m['from_study']+=res==goal
                continue
            m['word_hits']+=res==goal
            m['bit_hits']+=8-(res^goal).bit_count()
            m['lsb_hits']+=(res%2==goal%2)
            m['first_hits']+=(h<1<<n and res%2==goal%2)
    for arm,v in metrics.items():
        r=tests[arm]
        v.update(viable=len(models),covered=len(full),witness_at=trigger,transition=h%(1<<n),direction=h//(1<<n))
        for key,val in v.items():assert int(r[key])==val,(op,seed,mode,arm,key,r[key],val)
def main():
    cases=defaultdict(dict);agg=defaultdict(list)
    for x in load('results/trials.csv'):
        k=int(x['k']);a=x['learner'];task=x['task'];v=x['mode']
        cases[task,int(x['seed']),k,v][a]=x
        agg[task,k,v,a].append(x)
    cnt=0
    for (task,seed,k,v),rs in cases.items():
        if not (v=='worked' and k==1) and seed not in (0,2,11,57,130,201,255):continue
        n=256 if task=='neg' else 65536
        series=random.Random(137127+seed).sample(range(n),256 if n==256 else 264)
        check(task,seed,v,series[:k],series[8:],rs);cnt+=len(rs)
    for s in load('results/summary.csv'):
        rs=agg[s['task'],int(s['k']),s['mode'],s['learner']]
        assert len(rs)==int(s['sets'])==256
        hits=sum(int(r['word_hits']) for r in rs)
        assert hits==int(s['hits'])
        assert sum(5*int(r['word_hits'])>=4*int(r['tests']) for r in rs)==int(s['ge80_sets'])
        assert hits/sum(int(r['tests']) for r in rs)==float(s['word'])
    full=load('results/full_coverage.csv')
    assert Counter(r['task'] for r in full)=={'add':144,'sub':144,'neg':114}
    assert all(int(r['tests'])==int(r['retained']) for r in full)
    for task in ['add','sub','neg']:
        rs={r['learner']:r for r in load('results/chosen.csv') if r['task']==task and r['mode']=='worked'}
        w=int(rs['joint']['first_example'])
        check(task,0,'worked',[w],[x for x in range(256 if task=='neg' else 65536) if x!=w],rs)
        assert int(rs['retained']['word_hits'])==int(rs['retained']['tests'])
    print('OK',cnt,'independent records, plus three complete tests. Aggregates:',len(agg))
if __name__=='__main__':main()
