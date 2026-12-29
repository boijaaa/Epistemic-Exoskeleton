from experiment import *
import sensitivity
from fractions import Fraction
from functools import partial
def run_extra():
    par=tuple(json.loads((OUT/'selected.json').read_text())['D'])
    sensitivity.PAR=par
    scores=sensitivity.many([(p,None) for p in PROGRAMS],[build(i+200,'source') for i in range(12)])
    save('fresh_scores.csv',[dict(id=i,signal40=sensitivity.utility(v,0),questions=sum(row[1] for row in v)) for i,v in enumerate(scores)])
    training=list(csv.DictReader((OUT/'pair_scores.csv').open()))
    rank_rows=[]
    for fee in sensitivity.costs:
        values=[int(r['signal40'])-int(r['questions'])*fee for r in training]
        j=values.index(max(values))
        fresh=[sensitivity.utility(v,fee) for v in scores]
        i=fresh.index(max(fresh))
        loo=Counter()
        for k in range(12):
            s=[sensitivity.utility(v[:k]+v[k+1:],fee) for v in scores]
            loo[s.index(max(s))]+=1
        print(fee/40,j,i,1+sum(x>fresh[j] for x in fresh),loo,flush=True)
        rank_rows.append(dict(fee=fee/40,first=j,fresh=i,rank=1+sum(x>fresh[j] for x in fresh),ties=fresh.count(fresh[j]),jackknife=str(dict(loo))))
    save('rerank.csv',rank_rows)
    bounds=[]
    for r in training:
        mincost,maxcost=Fraction(0),Fraction(2,5)
        for t in training:
            dx=int(r['questions'])-int(t['questions'])
            dy=int(r['signal40'])-int(t['signal40'])
            if dx>0:maxcost=min(maxcost,Fraction(dy,40*dx))
            elif dx<0:mincost=max(mincost,Fraction(dy,40*dx))
            elif dy<0:break
            if maxcost<mincost:break
        else:
            bounds.append(dict(id=r['id'],low=str(mincost),high=str(maxcost)))
    save('ranges.csv',bounds)
    twin=[]
    # Last answer projects to 0 on the delayed probes. It misses observations 1 and 2 equally.
    # Both worlds use the same decision record, and the final-outcome reward remains -2.
    for j in [18,255,219,12]:
        for v in (1,2):
            q=[[0.,0.] for _ in range(32)]
            apply(q,[7,4,2],[1,2,0],2,v,PROGRAMS[j],'',None)
            twin.append(dict(id=j,signal=-2,observation=v,first_stop=q[7][0],first_go=q[7][1],middle_stop=q[4][0],middle_go=q[4][1]))
    save('twins.csv',twin)
    print(twin[2:4])
    ab=[]
    for task in ('source','unseen','poly','poly_rev'):
        for seed in range(1000,1032):
            data=build(seed,task)
            for mode in ['intact','block','only_past','erase_first','D','always','stop']:
                patch=PROGRAMS[255] if mode not in ('D','always','stop') else None
                stats,when,score=run(data,par,patch,None,mode,True,mode)
                for j,a in enumerate(stats):
                    ab.append(dict(task=task,seed=seed,mode=mode,phase=j,n=a[0],correct=a[1],queries=a[2],opened=a[3],signal=a[4],writes=a[5],past=a[6]))
    save('ablation.csv',ab)
    sums=[]
    for task in ('source','unseen','poly','poly_rev'):
        for mode in ['intact','block','only_past','erase_first','D','always','stop']:
            r=[t for t in ab if t['task']==task and t['mode']==mode]
            easy=[t for t in r if t['phase'] in ((1,3) if task=='poly_rev' else (2,4))]
            hard=[t for t in r if t['phase']%2!=(task=='poly_rev')]
            def ratio(z,v):return sum(t[v] for t in z)/sum(t['n'] for t in z)
            g=dict(task=task,mode=mode,accuracy=ratio(r,'correct'),hard=ratio(hard,'correct'),after=ratio(easy,'opened'),
                cost=ratio(r,'queries'),utility=ratio(r,'signal')-.05*ratio(r,'queries'),past=sum(t['past'] for t in r))
            sums.append(g)
            print(task,mode,*[round(g[x],4) for x in ('accuracy','hard','after','cost','utility','past')])
    save('effect.csv',sums)
if __name__=='__main__':run_extra()
