"""Independently score proof traces and audit both exploratory tests with the standard library."""
import itertools,gzip,csv,hashlib,json,random
from pathlib import Path
from collections import Counter,defaultdict
from check import layout,parse,witness,proposals,LOW,HIGH
import original
from foresight import score
from engine import start
D=Path('results')
def rows(name):
    with gzip.open(D/(name+'.csv.gz'),'rt',encoding='utf-8') as f:yield from csv.DictReader(f)
def verify_masks():
    pol=[''.join(p) for p in itertools.product('GSW',repeat=5)]
    data=Counter(); cost=[0]*243
    for r in rows('discovery'):
        wins=0;block=(int(r['seed'])-50000)//32
        for t in range(1,7):
            z=int(r['win'+str(t)],16)
            assert not wins & z and z.bit_length()<=243
            wins|=z
            if t>=4:data[t,block,wins]+=1
            if t<6:
                for j in range(243): cost[j]+=1-(wins>>j&1)
        for j in range(243):cost[j]+=1
    a=defaultdict(Counter)
    for (t,b,mask),cnt in data.items():
        for j,p in enumerate(pol):
            a[t,b][p]+=cnt*(mask>>j&1)
            a[t,-1][p]+=cnt*(mask>>j&1)
    sel=json.loads((D/'discovered.json').read_text())
    assert sum(cost)==sel['nominal_queries']
    for t in range(4,7):
        for b in [-1,0,1,2,3]:
            best=min(pol,key=lambda p:(-a[t,b][p],5-p.count('G'),p))
            assert best==sel['chosen_and_four_blocks'][str(t)][b+1]
    assert sel['chosen_and_four_blocks']['6'][0]=='GGWGG'
    with (D/'discovery_scores.csv').open() as f:
        agg=list(csv.DictReader(f))
    assert len(agg)==243
    assert len(set(r['effective'] for r in agg))==63
    for j,r in enumerate(agg):
        assert int(r['queries6'])==cost[j]
        for t in (4,5,6):
            assert a[t,-1][r['policy']]==int(r['hits'+str(t)])
    return sel

def validate(r,policies):
    width=3 if r['split']=='test' else 4
    project,first,pool,draw=layout(int(r['seed']),width)
    table=int(r['table'])
    assert width==3 or draw==table
    def label(x):return (table>>project[x])&1
    init=[(x,label(x)) for x in first]
    assert not witness(init)
    cache={}; firstq=set()
    for p in policies:
        h=parse(r['trace_'+p]); firstq.add(h[0])
        count=int(r[p])
        assert len(h)==min(6,count) and 1<=count<=7
        if r['trace_'+p] in cache:
            assert cache[r['trace_'+p]]==count
            continue
        obs=init.copy();available=set(pool)
        for j,(d,x,b) in enumerate(h,1):
            assert x in available and label(x)==b
            available.remove(x)
            obs.append((x,b))
            assert bool(witness(obs))==(j==count)
        cache[r['trace_'+p]]=count
    assert len(firstq)==1
    return init,pool

def slow(node,x,V):
    # Enumerate individual possible functions, then group them by the observed answer.
    o,z,left,pool=node
    ones=[i for i in range(256) if o>>i&1];zeros=[i for i in range(256) if z>>i&1]
    ids=[]
    while left:
        lsb=left & -left;ids.append(lsb.bit_length()-1);left-=lsb
    def proof(q,b,A,B):
        if b:return any(q&t==q for t in B)
        return any(q&t==t for t in A)
    total=0
    for b in [0,1]:
        sub=[i for i in ids if (V[x]>>i)&1==b]
        if not sub: continue
        if proof(x,b,ones,zeros):
            total+=len(sub);continue
        A=ones+([x] if b else []);B=zeros+([] if b else [x])
        total+=max(sum(proof(q,V[q]>>i&1,A,B) for i in sub) for q in pool if q!=x)
    return total

def main():
    for path in ('followup.sha256','lookahead.sha256'):
        digest,name=Path(path).read_text().split()
        assert hashlib.sha256(Path(name).read_bytes()).hexdigest()==digest
    sel=verify_masks()
    print('Discovery masks, schedules, cost and winner verified.',flush=True)
    size,V=original.stock(3)
    checked=0; counts=Counter()
    for dataset,ps in [('followup',['free','cap3','learn4','learn5','learn6']),
                       ('foresight',['free','cap3','plan','plan_cap3','split_info'])]:
        for r in rows(dataset):
            init,pool=validate(r,ps);counts[dataset,r['split']]+=1
            if dataset=='followup':
                assert r['trace_cap3']==r['trace_learn6']
            elif checked<80 and len(r['trace_plan'].split('|'))>=2:
                d,x,b=parse(r['trace_plan'])[0]
                truth=sum(v<<q for q,v in init)+(b<<x)
                rest=[q for q in pool if q!=x]
                node,_=start(truth,[q for q,v in init]+[x],tuple(rest))
                o,z,left,_=node
                if left.bit_count()>80:continue
                low=high=0
                for q,v in init+[(x,b)]:
                    if v:high|=HIGH[q]
                    else:low|=LOW[q]
                greedy,options=proposals(rest,left,V,low,high)
                a,c=options['L'],options['H']
                if a==c:continue
                u,v=slow(node,a,V),slow(node,c,V)
                assert u==score(node,a) and v==score(node,c)
                assert parse(r['trace_plan'])[1][0]==('L' if u>v else 'H' if v>u else greedy)
                checked+=2
    assert checked==80
    print('Verified all follow-up traces and 80 two-step vote calculations.',dict(counts))
if __name__=='__main__':main()
