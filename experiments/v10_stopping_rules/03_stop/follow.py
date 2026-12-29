"""Retrospective prediction checks, reward offsets, and equal-cost controls."""
from stop_test import *
def compare(allc):
    with (out/'decisions.csv').open() as f: ds=list(csv.DictReader(f))
    rows_=[]
    for seed in range(32):
        subset=[r for r in ds if r['policy']=='future8' and r['group']=='T' and int(r['seed'])==seed]
        seq=[allc[int(r['id'])] for r in subset]
        dec=[int(r['extra']) for r in subset]
        budget=sum(dec)
        # Randomized case priority. Finish each question sequence before moving to the next,
        # or give one query per active case in each round. No use of correctness.
        rng=random.Random(999000+seed)
        for style in ['finish','rounds']:
            scores=[]
            for rep in range(500):
                order=list(range(len(seq))); rng.shuffle(order)
                used=budget; d=[0]*len(order)
                while used:
                    for i in order:
                        inc=min(used,len(seq[i].suffix)-d[i],1 if style=='rounds' else 8)
                        d[i]+=inc;used-=inc
                    rng.shuffle(order)
                check(sum(d)==budget)
                scores.append(sum(c.right(k) for c,k in zip(seq,d)))
            rows_.append(dict(seed=seed,policy=style,budget=budget,learned=sum(c.right(k) for c,k in zip(seq,dec)),
                          trials=len(scores),control_mean=mean(scores)))
    write('random_budget.csv',rows_)
    for style in ['finish','rounds']:
        g=[r for r in rows_ if r['policy']==style]
        print(style,mean(r['control_mean'] for r in g),mean(r['learned']-r['control_mean'] for r in g))
def main2():
    allc=setup()
    known=[c for c in allc if c.part=='K']
    test=[c for c in allc if c.part in ('A3','B2')]
    mix=[c for c in allc if c.part in ('K','R')]
    compare(allc)
    ds=[]
    for seed in range(32):
        qs={n:defaultdict(lambda:[0.,0.]) for n in ('standard','retrospective','offset_matched')}
        qs['offset_matched']=defaultdict(lambda:[2.,2.])
        last=None
        def report(phase):
            for name,q in qs.items():
                for group,seq in (('T',test),('K',known)):
                    d=[decide(c,q,'count') for c in seq]
                    ds.append(dict(seed=seed,phase=phase,policy=name,group=group,**score_row(seq,d)))
        for phase,ep,c,ar,pr in feed(seed,known,mix,phases=(12,40,20)):
            if phase!=last and last:report(last)
            last=phase
            m=sum(1<<p for p in pr[:8])
            k=run(c,qs['standard'],'passive','count',.1,ar,m)
            k2=run(c,qs['offset_matched'],'passive','count',.1,ar,m,shift=2)
            check(k==k2)
            q=qs['retrospective']
            k=run(c,q,'passive','count',.1,ar,m)
            # After the task ends, use the same 8 outcomes to score earlier proposals.
            # No extra query, no unvisited state and no label directing the learner to stop.
            for j in range(k):
                val=q[c.path[j].n]
                target=1 if not (m&c.diff[j]) else -2
                val[0]+=.1*(target-val[0])
        report(last)
    write('retrospective.csv',ds)
    for p in ['standard','retrospective','offset_matched']:
        for phase in ['familiar','mixed','return']:
            print(p,phase,[(g,tuple(sum(int(t[key]) for t in ds if (t['policy'],t['phase'],t['group'])==(p,phase,g)) for key in ['correct','reopen','queries'])) for g in ['K','T']])
if __name__=='__main__':main2()
