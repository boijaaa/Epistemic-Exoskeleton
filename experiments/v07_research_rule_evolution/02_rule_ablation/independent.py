"""Independent, data-specific replay. Uses frozen queries and reconstructs all labels from the seeds."""
import csv,gzip,hashlib,json,random,itertools,sys,functools
from collections import Counter
from pathlib import Path
from guard import ROOT,inspect_bundle

DATA=ROOT/'data'/'observations.csv.gz'
EXPECTED='f152d95c8a04496e5ef2f835c2d9ed58987f9fbf11f05e2cf6f0fdfc22e125a8'

@functools.lru_cache(None)
def layout(seed,width):
    rng=random.Random(seed)
    features=rng.sample(range(8),width)
    ids=rng.sample(range(256),256)
    four=None
    if width==4:
        while True:
            t=rng.getrandbits(16)
            if (t&1) or t<32768:continue
            f=[(t>>j)&1 for j in range(16)]
            if not all(any(f[i]!=f[i^(1<<b)] for i in range(16)) for b in range(4)): continue
            if any(f[i]>f[i|1<<b] for i in range(16) for b in range(4)):
                four=t;break
    coords=[sum(((x>>f)&1)<<j for j,f in enumerate(features)) for x in range(256)]
    return coords,ids[:8],set(ids[32:128]),four
def proof(obs):
    return any(x&y==x for x,u in obs if u for y,v in obs if not v)
def replay(r):
    width=3 if r['split']=='test' else 4
    coords,init,pool,draw=layout(int(r['seed']),width)
    t=int(r['table'])
    if width==4:assert t==draw
    def label(x):return (t>>coords[x])&1
    first=[(x,label(x)) for x in init]
    assert not proof(first)
    counts=[]
    for field in ('free','cap3','plan','plan_cap3'):
        obs=list(first);used=set()
        history=r['trace_'+field].split('|')
        assert 1<=len(history)<=6
        if field in ('cap3','plan_cap3'):
            assert max(len(list(group)) for _,group in itertools.groupby(z[0] for z in history))<=3
        for j,z in enumerate(history,1):
            x=int(z[1:4]);v=int(z[5])
            assert z[0] in 'HL' and x in pool and x not in used and label(x)==v
            used.add(x);obs.append((x,v))
            witness=proof(obs)
            if j<len(history):assert not witness
        assert witness or j==6
        assert int(r[field])==(j if witness else 7)
        counts.append(int(witness))
    return counts

@functools.lru_cache(None)
def fixed():
    if hashlib.sha256(DATA.read_bytes()).hexdigest()!=EXPECTED:raise ValueError('Source mismatch')
    counts=Counter()
    visited=set()
    with gzip.open(DATA,'rt',encoding='utf-8') as f:
        for r in csv.DictReader(f):
            env,seed,t=r['split'],int(r['seed']),int(r['table'])
            assert (env,seed,t) not in visited
            visited.add((env,seed,t))
            block=(seed-80000)//8 if env=='test' else (seed-90000)//512
            assert 0<=block<16
            x=replay(r)
            for d in (1,2):
                counts[env,block,d,'n']+=1
                counts[env,block,d,'base']+=x[2*d-2]
                counts[env,block,d,'treated']+=x[2*d-1]
    assert len(visited)==20603
    return counts

def locked_evidence(protocol):
    ev=protocol['evaluation'];g=ev['dataset'];k=ev['block'];d=protocol['before']['lookahead']
    if g not in ('test','transfer') or d not in (1,2) or k not in range(16):raise ValueError('Unsupported protocol')
    evidence={s:fixed()[g,k,d,s] for s in ['n','base','treated']}
    return dict(evidence,before={'lookahead':d,'cap':False},after={'lookahead':d,'cap':True},
      evaluation=dict(metric='first_witness_by_budget',dataset=g,block=k,budget=6),complete=True,checked_counterexamples=True)

def run(obj):
    return inspect_bundle(dict(obj,evidence=locked_evidence(obj['protocol'])))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    if len(sys.argv)!=2:raise SystemExit('python independent.py results/shared_swap.json')
    problem=json.loads(Path(sys.argv[1]).read_text(encoding='utf-8'))
    v=run(problem)
    print(json.dumps(v,indent=2,ensure_ascii=False))
    raise SystemExit(int(bool(v['flags'])))
