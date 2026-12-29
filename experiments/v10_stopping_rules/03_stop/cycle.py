"""Two unannounced reversals and selective removal of retrospective scoring."""
from stop_test import *
def main3():
    allc=setup()
    known=[c for c in allc if c.part=='K']
    test=[c for c in allc if c.part in ('A3','B2')]
    mix=[c for c in allc if c.part in ('K','R')]
    data=[]
    for seed in range(32):
        qs={n:defaultdict(lambda:[0.,0.]) for n in ('standard','retrospective','remove')}
        prev=None
        def save(spot):
            cycle,phase,epoch=spot
            for name,q in qs.items():
                for g,seq in [('T',test),('K',known)]:
                    d=[decide(c,q,'count') for c in seq]
                    data.append(dict(seed=seed,cycle=cycle,phase=phase,epoch=epoch,policy=name,group=g,**score_row(seq,d)))
        for cycle in (1,2):
            for phase,epoch,c,ar,pr in feed(seed+100*(cycle-1),known,mix,phases=(12 if cycle==1 else 0,40,20)):
                spot=(cycle,phase,epoch)
                if prev and prev!=spot:save(prev)
                prev=spot
                m=sum(1<<p for p in pr[:8])
                for name,q in qs.items():
                    k=run(c,q,'passive','count',.1,ar,m)
                    if name=='retrospective' or (name=='remove' and (cycle==1 and phase!='return')):
                        for j in range(k):
                            val=q[c.path[j].n]
                            val[0]+=.1*((1 if not (m&c.diff[j]) else -2)-val[0])
        save(prev)
    write('cycles.csv',data)
    for cycle,phase,ep in [(1,'familiar',12),(1,'mixed',40),(1,'return',20),(2,'mixed',40),(2,'return',20)]:
        for p in qs:
            v=[r for r in data if (r['cycle'],r['phase'],r['epoch'],r['policy'])==(cycle,phase,ep,p)]
            print(cycle,phase,p,[(g,tuple(sum(r[k] for r in v if r['group']==g) for k in ('correct','reopen','queries'))) for g in ('K','T')])
if __name__=='__main__':main3()
