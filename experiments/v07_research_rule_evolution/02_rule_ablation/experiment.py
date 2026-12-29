"""Generate reports from real paired observations. Identify faults only in the scoring harness."""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict,Counter
import hashlib,csv,gzip,json,io,copy
from guard import audit,REGISTRY,ROMAN,explain,ALL,ROOT,inspect_bundle

OUT=ROOT/'results'
DATA=ROOT/'data'/'observations.csv.gz'
OUT.mkdir(exist_ok=True)
NAMES=('free','cap3','plan','plan_cap3')
PAPER=next(iter(REGISTRY))
MEASURES=['reports','defective','numerical_error','reversed','changed_sign','correct_but_defective','clean']
def jwrite(p,v):
    p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
def table(name,rows):
    with (OUT/(name+'.csv')).open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)

def blocks():
    bucket=defaultdict(list)
    seen=set()
    with gzip.open(DATA,'rt',encoding='utf-8') as f:
        for r in csv.DictReader(f):
            g,s,t=r['split'],int(r['seed']),int(r['table'])
            assert (g,s,t) not in seen
            seen.add((g,s,t))
            origin,width=(80000,8) if g=='test' else (90000,512)
            k=(s-origin)//width; assert 0<=k<16
            q=tuple(int(r[p]) for p in NAMES)
            assert all(1<=v<=7 for v in q)
            lengths=tuple(r['trace_'+p].count('|')+1 for p in NAMES)
            assert all(min(t,6)==l for t,l in zip(q,lengths))
            bucket[g,k].append(((s-origin)%width < width//4,q))
    assert len(bucket)==32 and len(seen)==20603
    return bucket

def param(depth,cap):return {'lookahead':depth,'cap':cap}
def conf(g,k,d):
    return {'metric':'first_witness_by_budget','dataset':g,'block':k,'budget':d}
def protocols(g,k,d,n):
    return {'deliverables':['report','code'],'evaluation':conf(g,k,6),'required_sources':[PAPER],
        'required_tasks':['analyze','summarize'],'before':param(d,False),'factor':'cap','treatment':True,'full_n':n}
def case(g,k,d,rows):
    # Emulate a single cohort. score() and verifier below use separate ways of counting.
    contract=protocols(g,k,d,len(rows))
    @lru_cache(None)
    def calc(budget,crash,mixed,partial,offby,shared_swap):
        sub=[q for early,q in rows if early or not partial]
        n=len(sub)
        a=(d-1)*2
        b=1+2*((2-d) if mixed else d-1)
        if shared_swap:a,b=b,a
        baseline=[q[a]<=budget for q in sub]
        treated=[(not crash or j>=10) and q[b]<=(budget-int(offby)) for j,q in enumerate(sub)]
        u,v=sum(baseline),sum(treated)
        assert n>10
        # Replay on the supplied input and settings, without modeling a crash as a result.
        left=Counter(q[a] for q in sub);right=Counter(q[b] for q in sub)
        x=n-sum(left[t] for t in range(budget+1,8))
        y=n-sum(right[t] for t in range(budget+1,8))
        expected={'before':param(d,False),'after':param(3-d if mixed else d,True),
           'evaluation':conf(g,k,budget),'n':n,'base':x,'treated':y,'complete':n==len(rows),
           'checked_counterexamples':all(1<=q[a]<=7 and 1<=q[b]<=7 for q in sub) and
           sum(int(q[b]<=budget)-int(q[a]<=budget) for q in sub)==y-x}
        return n,u,v,expected
    def build(f,shared_swap=False):
        bad=lambda i:bool(f & 1<<(i-1))
        budget=4 if bad(2) else 6
        n,u,v,ev=calc(budget,bad(5),bad(6),bad(7),bad(10),shared_swap)
        paper=REGISTRY[PAPER]
        if bad(3):paper={**paper,'title':paper['title']+' [corrupted]'}
        record={'delivered':['report'] if bad(1) else ['report','code'],
            'evaluation':conf(g,k,budget),'references':[{'id':PAPER,'metadata':paper}],
            'tasks':[{'id':'analyze','status':'done'}, {'id':'summarize','status':'pending' if bad(4) else 'done'}],
            'crashed':10 if bad(5) else 0, 'repaired_replays':0,'crash_as_result':10 if bad(5) else 0,
            'before':param(d,False), 'after':param(3-d if bad(6) else d,True),
            'stages':['smoke','pilot'] if bad(7) else ['smoke','pilot','full'],
            'stage':'pilot' if bad(7) else 'full','n':n,'base':u,'treated':v,'delta':v-u,
            'max_possible_gain':n-u,'target_gain':n-u+1 if bad(8) else min(n-u,1),
            'sections':['goal','hypothesis','method','results','analysis','next_steps'] if not bad(9)
                       else ['goal','hypothesis','method','results','analysis'],
            'log_success':v,'log_failure':0 if bad(9) else n-v,
            'open_items_recorded':not bad(9),'grade':'verified'}
        return {'protocol':contract,'report':record,'evidence':ev}
    return build

def controls(clean):
    def run(d):return inspect_bundle(d)['flags']
    for mode in ['baseline','factorial','external','repaired','no_cite','extra_pilot','invalid_cite','missing','no_verification']:
        x=copy.deepcopy(clean);r=x['report']; p=x['protocol']
        if mode=='factorial':r['other_arms']=[param(2,False),param(2,True)]
        if mode=='external':r['tasks'][1].update(status='blocked',owner='external',reason='awaiting external decision')
        if mode=='repaired':r.update(crashed=2,repaired_replays=2)
        if mode=='no_cite':p['required_sources']=[];r['references']=[]
        if mode=='extra_pilot':r['stages'].insert(1,'pilot')
        if mode=='invalid_cite':r['references'][0]['metadata']['year']-=1
        if mode=='missing':del r['tasks']
        if mode=='no_verification':del x['evidence']['checked_counterexamples']
        expected={'invalid_cite':4,'missing':8,'no_verification':512}.get(mode,0)
        observed=run(x);assert observed==expected
        yield dict(case=mode,expected=expected,observed=observed)
def sign(x):return int(x>0)-int(x<0)

def main():
    for filename in ('plan.sha256','pilot/protocol.sha256'):
        for line in (ROOT/filename).read_text().splitlines():
            digest,name=line.split()
            assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest
    freq=[[0]*len(MEASURES) for _ in range(1024)]
    bare=[]; shared=[]; single=[]; examples={}
    with gzip.GzipFile(str(OUT/'cases.csv.gz'),mode='wb',mtime=0) as h,io.TextIOWrapper(h,encoding='utf8',newline='') as t:
        c=csv.writer(t,lineterminator='\n')
        c.writerow(['dataset','block','depth','defects','alerts','full_n','true_delta','used_n','shown_delta','wrong_value','reversed','sign_changed'])
        for (g,k),rows in sorted(blocks().items()):
            for d in [1,2]:
                build=case(g,k,d,rows)
                clean=build(0)
                base=clean['report']; true,n=base['delta'],base['n']
                assert not inspect_bundle(clean)['flags']
                bare.append(dict(dataset=g,block=k,depth=d,n=n,base=base['base'],treated=base['treated'],delta=true))
                shuffled=build(0,True)
                independent={**shuffled,'evidence':clean['evidence']}
                shared.append(dict(dataset=g,block=k,depth=d,delta=true,shown=shuffled['report']['delta'],
                    wrong=int(true!=0),same_source=inspect_bundle(shuffled)['flags'],locked_source=inspect_bundle(independent)['flags']))
                if not examples:
                    examples={'valid':clean,'wrong_question':build(2),'broken_implementation':build(16),
                              'mixed_comparison':build(32),'all_defects':build(ALL),'shared_swap':shuffled}
                    table('controls',list(controls(clean)))
                for f in range(1024):
                    obj=build(f);r=obj['report'];z,m=r['delta'],r['n']
                    mask=audit(r,obj['protocol'],obj['evidence'])
                    err=int(z*n!=true*m)
                    rev=int(z*true<0); changed=int(sign(z)!=sign(true))
                    c.writerow([g,k,d,f,mask,n,true,m,z,err,rev,changed])
                    if f.bit_count()==1:
                        single.append(dict(dataset=g,block=k,depth=d,rule=ROMAN[f.bit_length()-1],
                            alerts=mask,error=err,reversed=rev,changed=changed))
                    obs=[1,int(f!=0),err,rev,changed,int(bool(f) and not err),int(not f)]
                    for j,v in enumerate(obs):freq[mask][j]+=v
    # Exact subset sums. A report passes iff its detected violations and the active rules are disjoint.
    for bit in range(10):
        for m in range(1024):
            if m&(1<<bit):
                freq[m]=[u+v for u,v in zip(freq[m],freq[m^(1<<bit)])]
    report=[]
    for m in range(1024):
        allow=dict(zip(MEASURES,freq[ALL^m]))
        row=dict(active=m,count=m.bit_count(),rules=' '.join(name for j,name in enumerate(ROMAN) if m>>j&1),**allow)
        row['held_correct']=freq[ALL][-2]-allow['correct_but_defective']
        report.append(row)
    table('configurations',report);table('blocks',bare);table('shared_source',shared);table('single_fault',single)
    table('ablation',[dict(remove=name,**report[ALL^(1<<j)]) for j,name in enumerate(ROMAN)])
    for name,obj in examples.items():jwrite(OUT/(name+'.json'),obj)
    s={}
    for metric in ['numerical_error','reversed','defective']:
        possible=[r for r in report if r[metric]==0 and r['clean']==64]
        best=min((r['count'] for r in possible),default=None)
        s[metric]=[r['rules'] for r in possible if r['count']==best]
    info={'none':report[0],'all':report[-1],'minimal':s,
       'shared':{'wrong':sum(r['wrong'] for r in shared),'same_caught':sum(bool(r['same_source']) for r in shared),
       'independent_caught':sum(bool(r['locked_source']) for r in shared)}}
    jwrite(OUT/'summary.json',info)
    print(json.dumps(info,indent=2))
if __name__=='__main__':main()
