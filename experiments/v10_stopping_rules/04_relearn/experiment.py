"""Online stopping-rule synthesis. Python 3.10+, standard library only."""
from collections import namedtuple,Counter,defaultdict
from itertools import combinations,product
from concurrent.futures import ProcessPoolExecutor
import math,csv,json,random,statistics as st,os
from pathlib import Path
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'results'
OUT.mkdir(exist_ok=True)
def save(file,data):
    with (OUT/file).open('w',newline='',encoding='utf8') as f:
        w=csv.DictWriter(f,list(data[0]),lineterminator='\n')
        w.writeheader();w.writerows(data)
def need(x):
    if not x:raise RuntimeError('check failed')
Trial=namedtuple('Trial','phase label states proposals labels exact')
# phase, label, and exact are kept for reporting and never passed to the learner.
def x(q):
    j,i=divmod(q,16)
    return i.bit_count()%2+2*(j.bit_count()%2)+4*(i%8)+32*(j%8)
def readcat():
    groups=defaultdict(list)
    with (ROOT/'output/catalog.csv').open() as f:
        for r in csv.DictReader(f):
            used={q for a,q,*_ in json.loads(r['prefix']) if isinstance(q,int)}
            used.update(q for q,_ in json.loads(r['additional']))
            legal=tuple(x(q) for q in range(256) if q%16 and q//16 and q not in used)
            truth=int(r['truth'],16)
            props=[int(a,16) for a in json.loads(r['prediction'])]
            part='T' if r['group'] in ('A3','B2') else r['group']
            groups[part].append((int(r['id']),json.loads(r['n']),props,truth,legal))
    need([len(groups[t]) for t in 'KRT']==[11,93,24])
    return groups
groups=readcat()
def build(seed,task):
    # K and R are sampled for search. Fresh order/probes for replay. T, poly are held out.
    gen=random.Random(seed)
    probes=random.Random(seed+718231)
    data=[]
    for phase in range(5):
        hard=phase%2
        length=gen.randint(96,160)
        for _ in range(length):
            if task in ('poly','poly_rev'):
                # Four unknown Newton coefficients in {0,1}; possible completions halve at every point.
                if task=='poly_rev':hard=1-phase%2
                mask=gen.randrange(1,16) if hard else 0
                a,b=gen.randrange(-10,11),gen.randrange(-5,6)
                def f(u):return a+b*u+sum(((mask>>k)&1)*math.comb(u,k+2) for k in range(4))
                source=[f(u) for u in range(6)]
                diff=[]
                for _j in range(6):
                    diff.append(source[0]);source=[q-p for p,q in zip(source,source[1:])]
                pick=probes.sample(range(6,30),8)
                def extend(k):return tuple(sum(diff[h]*math.comb(u,h) for h in range(k+2)) for u in pick)
                proposals=[extend(k) for k in range(5)]
                data.append(Trial(phase,mask,[16,8,4,2,1],proposals,tuple(f(u) for u in pick),[mask>>k==0 for k in range(5)]))
            else:
                batch=(groups['R']+groups['K'] if task=='source' else groups['T']) if hard else groups['K']
                id_,ns,pr,y,legal=gen.choice(batch)
                idx=probes.sample(legal,8)
                def sample(v):return sum(((v>>i)&1)<<k for k,i in enumerate(idx))
                data.append(Trial(phase,id_,ns,list(map(sample,pr)),sample(y),[v==y for v in pr]))
    return data
# Declarative finite grammar. No named operation for evaluating former stops.
# row indices: 0 to k, where k is the returned row. Vector registers:
# I current iterator's stored proposal, H first, L last, O new observation.
def grammar():
    for scope in ['all','first','last','except_last']:
        for left,right in combinations('IHLO',2):
            if (scope=='first' and 'I' in (left,right)) or (scope=='last' and 'I' in (left,right)):continue
            for yes,no in [(1,-2),(-2,1),(1,0),(0,1),(0,-2),(-2,0)]:
                for action,rate in product([0,1],[.03,.1,.4]):
                    yield (scope,left,right,yes,no,action,rate)
PROGRAMS=[None]+list(grammar())
BASE=(.1,1.,.025,'ema')
PARAMS=list(product([.03,.1,.4],[1.,.9],[.025,.1,.3],['ema','mean']))
# Individual thresholds can discard a generated patch once; they do not reset learned values.
GUARDS=[None]+list(product(['loss','spent','change'],[8,24,64],['lt','ge'],[.125,.5,.875]))
def apply(q,states,pr,k,y,patch,damage,stats):
    scope,l,r,yes,no,a,eta=patch
    span=range(k+1) if scope=='all' else (0,) if scope=='first' else (k,) if scope=='last' else range(k)
    registers={'H':pr[0],'L':pr[k],'O':y}
    for i in span:
        if damage=='block' and i<k:continue
        if damage=='only_past' and i==k:continue
        registers['I']=pr[k] if damage=='replace' and i<k else pr[i]
        if damage=='erase_first':registers['H']=pr[k]
        target=yes if registers[l]==registers[r] else no
        val=q[states[i]]
        val[a]+=eta*(target-val[a])
        if stats is not None:
            stats[0]+=1
            if i<k: stats[1]+=1
def run(data,par=BASE,patch=None,guard=None,damage='',detail=False,policy='train',account=False):
    alpha,gamma,fee,method=par
    q=[[0.,0.] for i in range(32)]
    # Persistent log in B–F. C reads all past targets addressing the same cell.
    # Sum and count are sufficient statistics for averaging that history online.
    sums=[[0.,0.] for _ in q];counts=[[0,0] for _ in q]
    archive=[]
    events=[]
    dropped=0;total=0;on=patch;queries=0
    if detail:by_phase=[[0]*11 for _ in range(5)]
    for step,rec in enumerate(data,1):
        states=rec.states
        last=len(states)-1
        for k,n in enumerate(states):
            val=q[n]
            go=k<last and (policy=='always' or (policy!='stop' and val[1]>val[0]+1.e-12))
            if not go:break
            nxt=q[states[k+1]]
            target=gamma*(max(nxt) if k+1<last else nxt[0])-fee
            if method=='mean':
                counts[n][1]+=1;sums[n][1]+=target;val[1]=sums[n][1]/counts[n][1]
            else:val[1]+=alpha*(target-val[1])
        # Only now is the eight-point signal available.
        pr=rec.proposals[:k+1];y=rec.labels
        signal=1 if pr[k]==y else -2
        if method=='mean':
            counts[n][0]+=1;sums[n][0]+=signal;val[0]=sums[n][0]/counts[n][0]
        else:val[0]+=alpha*(signal-val[0])
        if policy!='A':archive.append((states[:k+1],pr,y,signal))
        stt=[0,0] if detail else None
        if on:apply(q,states,pr,k,y,on,damage,stt)
        total+=40*signal-k;queries+=k
        if on and guard:
            metric,window,direction,th=guard
            events.append(int(signal<0) if metric=='loss' else int(k>0) if metric=='spent' else int(pr[0]!=pr[k]))
            if len(events)>=window:
                rate=sum(events[-window:])/window
                if (rate<th)==(direction=='lt'):
                    dropped=step;on=None
        if detail:
            good=rec.exact[k]
            fields=(1,good,k,k>0,signal,stt[0],stt[1],rec.exact[0],(not rec.exact[0]) and good,rec.exact[0] and not good,signal==1)
            row=by_phase[rec.phase]
            for j,v in enumerate(fields):row[j]+=int(v)
    if detail:return by_phase,dropped,total
    if account:return total+queries,queries,dropped
    return total
def pool_eval(item):
    par,p,g=item
    return sum(run(d,par,p,g) for d in TRAIN)
def rank(candidates,ds):
    global TRAIN
    TRAIN=ds
    jobs=list(candidates)
    # A single process also works on Windows. fork only shares read-only fixtures.
    if os.name=='posix' and os.environ.get('SERIAL')!='1':
        import multiprocessing as mp
        with ProcessPoolExecutor(4,mp_context=mp.get_context('fork')) as ex:
            scores=list(ex.map(pool_eval,jobs,chunksize=4))
    else:scores=list(map(pool_eval,jobs))
    return scores,max(range(len(jobs)),key=lambda i:scores[i])
def main():
    train=[build(i,'source') for i in range(12)]
    s,d=rank(((p,None,None) for p in PARAMS),train)
    par=PARAMS[d]
    print('D',d,par,max(s),flush=True)
    save('D.csv',[dict(id=i,parameters=str(o),score40=s[i]) for i,o in enumerate(PARAMS)])
    s,e=rank(((par,p,None) for p in PROGRAMS),train)
    patch=PROGRAMS[e]
    print('E',len(s),e,patch,s[0],max(s),len([v for v in s if v==max(s)]),flush=True)
    save('E.csv',[dict(id=i,program=str(o),score40=s[i]) for i,o in enumerate(PROGRAMS)])
    guardtrain=[build(100+i,'source') for i in range(12)]
    s,f=rank(((par,patch,g) for g in GUARDS),guardtrain)
    guard=GUARDS[f]
    print('F',f,guard,s[0],max(s),flush=True)
    save('F.csv',[dict(id=i,guard=str(o),score40=s[i]) for i,o in enumerate(GUARDS)])
    (OUT/'selected.json').write_text(json.dumps(dict(D=par,E=patch,F=guard),indent=2)+'\n')
    evaluate(par,patch,guard)
def evaluate(par,patch,guard):
    methods={'A':(BASE,None,None,'','A'),'B':(BASE,None,None,'','B'),'C':((.1,1.,.025,'mean'),None,None,'','C'),
             'D':(par,None,None,'','D'),'E':(par,patch,None,'','E'),'F':(par,patch,guard,'','F'),
             'block':(par,patch,None,'block','E'),'replace':(par,patch,None,'replace','E'),
             'stop':(BASE,None,None,'','stop'),'always':(BASE,None,None,'','always'),
             'reference':(BASE,('except_last','I','O',1,-2,0,.1),None,'','reference')}
    rows_=[]
    fields='cases correct questions reopened signal writes earlier_writes initial_correct saved spoiled pass8'.split()
    for task in ('source','unseen','poly','poly_rev'):
        for seed in range(1000,1032):
            data=build(seed,task)
            for key,(p,prog,g,damage,policy) in methods.items():
                stats,when,score=run(data,p,prog,g,damage,True,policy)
                for phase,counts in enumerate(stats):
                    rows_.append(dict(task=task,seed=seed,method=key,phase=phase,discard=when,**dict(zip(fields,counts))))
    save('episodes.csv',rows_)
    stats=[]
    for task in ('source','unseen','poly','poly_rev'):
        for method in methods:
            group=[r for r in rows_ if r['task']==task and r['method']==method]
            hard=[r for r in group if (r['phase']%2==1)!=(task=='poly_rev')]
            back=[r for r in group if r['phase'] in ((1,3) if task=='poly_rev' else (2,4))]
            def ratio(g,k):return sum(r[k] for r in g)/sum(r['cases'] for r in g)
            stats.append(dict(task=task,method=method,n=sum(r['cases'] for r in group),exact=ratio(group,'correct'),
                hard=ratio(hard,'correct'),after_reopen=ratio(back,'reopened'),q=ratio(group,'questions'),
                utility=ratio(group,'signal')-.025*ratio(group,'questions'),
                exact_utility=3*ratio(group,'correct')-2-.025*ratio(group,'questions'),
                drops=sum(bool(r['discard']) for r in group if r['phase']==0),earlier=sum(r['earlier_writes'] for r in group)))
            if task!='poly_rev':
                t=stats[-1]
                print(task,method,*[round(t[k],4) for k in ('exact','hard','after_reopen','q','utility','exact_utility','drops')])
    save('summary.csv',stats)
if __name__=='__main__':main()
