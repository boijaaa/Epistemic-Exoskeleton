"""Compose the v0.3 obstruction detector with the two frozen v0.4 update programs.
No named target operator is used in training. Code under source/ is unmodified.
"""
from pathlib import Path
import csv,json
from functools import lru_cache
from itertools import combinations,permutations,product
from collections import Counter,defaultdict
from source.v03 import engine as sym
from source.v04 import experiment as online

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'results'
data=json.loads((ROOT/'source/kosen/stimuli.json').read_text())
# Only the problem and final answer of each study example are exposed to inference.
STUDY={k:tuple(map(int,v)) for k,v in data['study'].items()}
LETTERS=tuple(sorted(data['symbols']))
PAIRS=tuple(sorted(STUDY))
with (ROOT/'source/v04/results/systematic.csv').open() as f:
    SYS=list(csv.DictReader(f))[-1]['prefix']
METHODS=json.loads((ROOT/'source/v04/results/methods.json').read_text())
GP=next(r['evolve'] for r in METHODS if r['seed']==22)
def save(name,rows):
    with (OUT/name).open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n');w.writeheader();w.writerows(rows)
def word(row):return ''.join(map(str,row))
def lifted(a,b,c):
    # Repeated wires introduce neither extra constants nor learned values.
    return sum(t<<i for i,t in enumerate([a,b,c,a,b,c,a,b]))
ROWS=tuple(product(range(2),repeat=3))
@lru_cache(None)
def obstruction(q,order):
    hits=[]
    ids=[lifted(*ROWS[i]) for i in order];ys=[STUDY[q][i] for i in order]
    sigs=list(sym.failures(ids,ys,hits))[-1]
    return tuple(sigs),tuple((sig,tuple(order[i] for i in ix)) for sig,ix in hits)
def records(qs,order=tuple(range(8))):
    seen={};allpairs=[];newpairs=[]
    for q in qs:
        sigs,hits=obstruction(q,order)
        for (xs,y),ix in hits:
            for x in xs:
                if len(set(x))==2:
                    item=(q,ix,x,y)
                    allpairs.append(item)
                    if (xs,y) not in seen:newpairs.append(item)
            seen.setdefault((xs,y),None)
    return tuple(seen),newpairs,allpairs
def stream(items):
    return tuple((v,u) for _,_,x,y in items for v,u in zip(x,y))
@lru_cache(None)
def trained(program,examples,epochs=1,silent=False):
    """Frozen v04 update. Apply to (signal bit, requested output) in observation order.
    Do not use the v03 slot binder here. Return weight trace after each error check."""
    if not examples:return '',()
    z=online.signals(1).tolist()
    lut=online.compile_program(program)
    w=(0,0);trace=[]
    for x,y in examples*epochs:
        p=int(sum(a*b for a,b in zip(w,z[x]))>0)
        e=int(p!=y) if not silent else 0
        w=tuple(int(lut[p,e,b,a+online.R]) for a,b in zip(w,z[x]))
        trace.append((x,y,p,e,*w))
    return word(int(sum(a*b for a,b in zip(w,r))>0) for r in z),tuple(trace)
@lru_cache(None)
def allowed(log,proposal):
    return all(y in sym.closure(xs,proposal) for xs,y in log)
@lru_cache(None)
def library(table):
    return tuple(sym.closure(((0,0,1,1),(0,1,0,1)),table))
def run_update(log,items,program,epochs=1,silent=False):
    try_table,trace=trained(program,stream(items),epochs,silent)
    return (try_table if allowed(log,try_table) else ''),try_table,len(trace)
def sets():
    for qs in combinations(PAIRS,3):
        chars=tuple(sorted(set(''.join(qs))))
        if len(chars)==4:yield qs,chars
@lru_cache(None)
def local(log,observations,program,epochs=1,silent=False,mode='split'):
    # A new proposal may be checked against every obstruction. Which candidate
    # fits is judged using the observed failures alone, without a test label.
    proposed=[]
    for i in range(0,len(observations),2):
        sample=observations[i:i+2] if mode=='split' else observations[:i+2]
        t=trained(program,sample,epochs,silent)[0]
        proposed.append(t)
    if mode=='pool': proposed=proposed[-1:]
    return next((t for t in proposed if allowed(log,t)),'')
@lru_cache(None)
def two(f,g):return tuple(g[2*x+y] for x in f for y in (0,1))
@lru_cache(None)
def three(f,g,h):return tuple(h[2*x+y] for x in f for y in g)
@lru_cache(None)
def possibilities(lib):
    m=defaultdict(list)
    for a,b in product(lib,repeat=2):m[two(a,b)].append((a,b))
    return m
def infer(qs,lib):
    # Solve the equations by joining consistent variable assignments.
    cand=[{}];pairs=possibilities(lib)
    for q in qs:
        a,b=q
        cand=[{**p,a:f,b:g} for p in cand for f,g in pairs.get(STUDY[q],())
              if (a not in p or p[a]==f) and (b not in p or p[b]==g)]
    return cand
@lru_cache(None)
def score_one(keys,models):
    # Agreement does not depend on the hidden answer. No labels enter this score.
    if not models:return (0,0)
    starts=ends=0
    for i,j,k in permutations(range(len(keys)),3):
        starts+=len({p[i] for p in models})==1
        ends+=len({three(p[i],p[j],p[k]) for p in models})==1
    return starts,ends
def score(keys,c):
    return score_one(keys,tuple(tuple(p[i] for i in keys) for p in c))
def tests_only(keys,models):
    # Post-hoc integrity check for synthetic questions, excluded from inference.
    for q in permutations(keys,3):
        assert data['test'][''.join(q)] in {word(three(*(p[x] for x in q))) for p in models}
def question(qs,keys,c):
    best=0;ask=None
    if len(c)<2:return None
    for i,j in permutations(keys,2):
        if i+j in qs:continue
        for row in range(8):
            n=sum(two(p[i],p[j])[row] for p in c)
            bal=min(n,len(c)-n)
            if bal>best:best,ask=bal,(i+j,row)
    return ask
def query(c,q,row):
    ok=STUDY[q][row]
    return [p for p in c if two(p[q[0]],p[q[1]])[row]==ok]
def active(qs,keys,c):
    ans=[]
    for b in range(3):
        first,final=score(keys,c)
        a=question(qs,keys,c) if b<2 else None
        ans.append(dict(examples=' '.join(qs),budget=b,n=len(c),first=first,final=final,
                    next_pair=a[0] if a else '',row=a[1] if a else '',observed=STUDY[a[0]][a[1]] if a else ''))
        if a:c=query(c,*a)
    return ans
def one_random(qs,keys,c):
    if len(c)==1:return 72,72*24
    num=full=hits=0
    for i,j in permutations(keys,2):
        if i+j in qs:continue
        for row in range(8):
            s=score(keys,query(c,i+j,row))[1];num+=1
            hits+=s;full+=s==24
    assert num==72
    return full,hits
def summarize(trials):
    g=defaultdict(list)
    for r in trials:g[r['arm']].append(r)
    out=[]
    for arm,rows in g.items():
        n=len(rows);assert n==2100
        agreed=sum(r['final'] for r in rows)
        out.append(dict(arm=arm,sets=n,unary=sum(r['op']=='10' for r in rows),
            fit=sum(r['survivors']>0 for r in rows),first=sum(r['first'] for r in rows),
            final=agreed,total=24*n,final_rate=agreed/(24*n),perfect=sum(r['final']==24 for r in rows),
            ge80=sum(r['final']>=20 for r in rows)))
    return out
def main():
    OUT.mkdir(exist_ok=True)
    arms=[];traces=[];questions=[];uniform=[];joint_arms=defaultdict(Counter)
    pgrams=[(d['seed'],arm,d[arm]) for d in METHODS for arm in ('evolve','untrained','random_search','permuted')]
    # The original 3-input search bank affects the choice of frozen rule only.
    prior=set(map(tuple,online.task_bank()[0].tolist()))
    prior|={tuple(r[int(f'{i:03b}'[::-1],2)] for i in range(8)) for r in prior}
    ex_rows=[]
    original={}
    with (ROOT/'source/kosen/paired_permutation.csv').open() as f:
        for d in csv.DictReader(f):
            if d['width']=='4':original[d['examples']]=(int(d['0_first']),int(d['0_table']),int(d['survivors']))
    for qs,keys in sets():
        examples=' '.join(qs)
        log,items,full=records(qs)
        obs=stream(items)
        v3=sym.induce(log)[1]
        def fit(prog,epochs=1,mode='split',silent=False):
            return local(log,obs,prog,epochs,silent,mode)
        proposed={'AND_OR':'','v03_bind':v3,
            'systematic_split_1':fit(SYS),'systematic_split_2':fit(SYS,2),
            'gp22_pooled_last':fit(GP,mode='pool'),'gp22_pooled_checked':fit(GP,mode='checkpoint'),
            'systematic_pooled_last':fit(SYS,mode='pool'),'systematic_pooled_checked':fit(SYS,mode='checkpoint'),
            'gp22_silent':fit(GP,silent=True),'joint_gp22':fit(GP),
            'joint_gp22_symmetric':fit(GP)}
        assert len(library(''))==4
        main_op=proposed['joint_gp22']
        assert main_op==v3 and len(library(main_op))==16
        c=infer(qs,library(main_op))
        tests_only(keys,c)
        assert c
        fullscore=score(keys,c)
        ov=int(any(STUDY[q] in prior for q in qs))
        sym_lib=tuple(f for f in library(main_op) if f[1]==f[2])
        symmetric=infer(qs,sym_lib)
        tests_only(keys,symmetric)
        assert not infer(qs,library(''))
        for arm,op in proposed.items():
            pool=(symmetric if arm.endswith('_symmetric') else c) if op else []
            assert not op or op==main_op
            first,final=score(keys,pool)
            arms.append(dict(examples=examples,arm=arm,op=op,gate_count=(len(sym_lib) if arm.endswith('_symmetric') else len(library(op))),
                   survivors=len(pool),first=first,final=final,order_overlap=ov))
        a,b,n_orig=original[examples]
        arms.append(dict(examples=examples,arm='kosen_prior6',op='given',gate_count=6,survivors=n_orig,first=a,final=b,order_overlap=ov))
        questions.extend(active(qs,keys,c))
        v,w=one_random(qs,keys,c)
        uniform.append(dict(examples=examples,choices=72,perfect=v,fixed=w,total=1728))
        for seed,arm,pr in pgrams:
            result=fit(pr)
            ct=joint_arms[seed,arm,pr]
            ct['sets']+=1;ct['unary']+=result==main_op
            ct['final']+=(fullscore[1] if result else 0)
        for n,(q,ix,x,y) in enumerate(items):
            t,ws=trained(GP,tuple(zip(x,y)))
            traces.append(dict(examples=examples,id=n,q=q,rows=' '.join(map(str,ix)),signal=word(x),
                          desired=word(y),suggested=t,clear=int(allowed(log,t)),weights_after=repr(ws[-1][-2:])))
        if examples in ('PT QP RP','PQ PT RP') or (not ex_rows and len(c)==4):
            ex_rows.append(dict(examples=examples,models=[{k:word(z[k]) for k in keys} for z in c],request=questions[-3:]))
    summary=summarize(arms)
    save('arms.csv',arms);save('summary.csv',summary)
    save('witnesses.csv',traces);save('questions.csv',questions);save('random_bit.csv',uniform)
    save('frozen_seeds.csv',[dict(seed=i,source=arm,prefix=p,**c) for (i,arm,p),c in joint_arms.items()])
    (OUT/'details.json').write_text(json.dumps(dict(methods=dict(gp22=GP,systematic=SYS),examples=ex_rows,
        and_or=list(map(word,library(''))),generated=list(map(word,library(main_op)))),indent=2)+'\n')
    print('summary',*summary,sep='\n')
    for b in range(3):
        s=[r for r in questions if r['budget']==b]
        print(b,Counter(r['n'] for r in s),sum(r['final'] for r in s),sum(r['first'] for r in s))
    for arm in ('evolve','untrained','random_search','permuted'):
        print(arm,Counter(c['unary'] for (i,a,p),c in joint_arms.items() if a==arm))
if __name__=='__main__':main()
