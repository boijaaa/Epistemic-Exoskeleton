"""Previously undecided tests on held-out reports. See EXTRA.md."""
import csv,io,random,hashlib
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from statistics import mean,median
from run import write,jsonwrite,record,probe,ROOT,OUT,dump
from learner import Inducer,warn
from world import order,make,sequence,KEYS
import os

def decisions(rep,functions):
    ix=order(rep)
    def raw(x,j):return x[ix.index(j)]
    out=[]
    for split in ('test','transfer'):
        rows=make(rep,400,512,'B',split)
        for a,b,i,j,tag in [(0,1,2,3,'budget'),(2,3,0,1,'depth')]:
            count=passed=withdraw=both=0
            for x,y,e in rows:
                if raw(x,a)==raw(x,b) or raw(x,i)!=raw(x,j) or raw(x,4)!=raw(x,5) or raw(x,6)!=raw(x,7) or y:continue
                twin=list(x);twin[ix.index(b)]=raw(x,a)
                stay=[int(fn(x)) for fn in functions]
                no=[int(fn(tuple(twin))) for fn in functions]
                count+=1;passed+=int(not any(no))
                withdraw+=int(stay==[1,0,1])
                both+=int(stay==[1,0,1] and not any(no))
            out.append(dict(rep=rep,split=split,pair=tag,n=count,cycle=withdraw,clean_pass=passed,joint=both))
    return out

def twinset(rep,split,n):
    ix=order(rep)
    raw=make(rep,512,4*n,'A',split,rate=0)
    visible=[]
    rng=random.Random(f'independent-{rep}')
    key=rng.randrange(8)
    for x,y,(delta,m,gold,N) in raw:
        assert y==0 and delta==gold and m==N
        if delta==0:continue
        u,v=x[ix.index(8)],x[ix.index(6)]
        assert v-u==delta
        echo=[u,v,u,v]+[rng.randint(max(0,u-5),min(N,u+5)) for _ in range(4)]
        rng.shuffle(echo)
        # Same local inputs and replicated estimates in both worlds. Only the independent read can differ.
        for orientation in (0,1):
            independent=list(echo)
            independent[key]=v if orientation else u
            truth=-gold if orientation else gold
            bad=int(delta!=truth)
            visible.append((x,bad,tuple(echo),tuple(independent)))
        if len(visible)==n*2:break
    assert len(visible)==n*2
    return visible,key

def extra_rep(rep):
    h=sequence(rep)
    l=Inducer()
    saved=[]
    for t,b in enumerate(h):
        l.learn([r[0] for r in b],[r[1] for r in b])
        if t in (7,15,23):
            state=l.policies()['segment']
            saved.append(lambda x,s=state:warn(s,x))
    pairs=decisions(rep,saved)
    replay=[]
    for repair in (False,True):
        model=Inducer()
        for t in range(24):
            batch=h[t%8]
            x=[r[0] for r in batch]
            labels=[0 if repair and 8<=t<16 else r[1] for r in batch]
            program=model.policies()['segment']
            err=sum(warn(program,a)!=y for a,y in zip(x,labels))
            model.learn(x,labels)
            new=model.policies()['segment']
            replay.append(dict(rep=rep,repair=int(repair),round=t+1,err=err,
                active=len(new),clauses=dump(rep,new,True),start=model.opt[-1][1][-1]+1))
    blind=[]
    sets={p:twinset(rep,p,n) for p,n in [('train',256),('test',128),('transfer',128)]}
    indices=order(rep)
    for condition in ('local','echo','independent'):
        def view(r):
            return r[0]+(() if condition=='local' else r[2] if condition=='echo' else r[3])
        bank,key=sets['train']
        model=Inducer()
        model.learn([view(r) for r in bank],[r[1] for r in bank])
        prog=model.policies()['segment']
        for split in ('test','transfer'):
            test,slot=sets[split]
            assert key==slot
            matches=sum(warn(prog,view(r))==r[1] for r in test)
            blind.append(dict(rep=rep,source=condition,split=split,n=len(test),correct=matches,
                   extra_id=key if condition=='independent' else '',expression=str(prog),
                   found=int(condition=='independent' and any(24+key in p[:2] for p in prog))))
    return pairs,replay,blind

def load(name):
    with (OUT/(name+'.csv')).open() as f:return list(csv.DictReader(f))
def main():
    assert hashlib.sha256((ROOT/'EXTRA.md').read_bytes()).hexdigest()==(ROOT/'extra.sha256').read_text().split()[0]
    with ProcessPoolExecutor(max_workers=int(os.environ.get('JOBS',6))) as pool:
        data=list(pool.map(extra_rep,range(24)))
    pairs,seq,blind=[[r for part in data for r in part[k]] for k in range(3)]
    for name,rows in zip(('matched','identical','shared'),(pairs,seq,blind)):write(name,rows)
    rows=load('totals')
    p={r['method']:r for r in rows if r['env']=='ABA'}
    cross=(int(p['append']['false_alarm'])-int(p['segment']['false_alarm']))/(int(p['segment']['miss'])-int(p['append']['miss']))
    costs=[]
    for weight in (1,2,4,5,10):
        for m,r in p.items():
            costs.append(dict(miss_cost=weight,method=m,total_cost=weight*int(r['miss'])+int(r['false_alarm'])))
    write('costs',costs)
    print('Crossover',cross)
    by={c:{'correct':sum(b['correct'] for b in blind if b['source']==c),
         'n':sum(b['n'] for b in blind if b['source']==c),'use':sum(b['found'] for b in blind if b['source']==c)//2}
          for c in ('local','echo','independent')}
    print('Blind',by)
    cf={k:sum(r[k] for r in pairs) for k in ['joint','n']}
    print('Same pair',cf)
    recs=[]
    for repair in range(2):
        for t in range(1,25):
            q=[r for r in seq if r['repair']==repair and r['round']==t]
            recs.append(dict(repair=repair,round=t,all_off=sum(v['active']==0 for v in q),
                             errors=sum(v['err'] for v in q),n=len(q)*64))
    write('identical_rounds',recs)
    print('Identical inputs',[r for r in recs if r['round'] in (8,9,10,16,17,18,24)])
    g=np.array([float(a['gap_pp']) for a in load('cycle')])
    ci=np.quantile(np.random.default_rng(7211).choice(g,(10000,24)).mean(axis=1),[.025,.975]).tolist()
    details={'cost_crossover':cross,'blind':by,'matched':cf,'gap_pp':np.mean(g),'gap_median':np.median(g),
           'paired_bootstrap':ci,'wins':int(sum(g>0))}
    print(details)
    jsonwrite('extra',details)
if __name__=='__main__':main()
