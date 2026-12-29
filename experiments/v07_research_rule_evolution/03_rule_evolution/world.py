"""Research simulator. All access to true outcomes is confined to this module and the scorers."""
from pathlib import Path
import random,csv,gzip,functools
ROOT=Path(__file__).resolve().parent
GROUPS={'A':('budget','depth'),'B':('sample','tally')}
KEYS=['planned_budget','initial_budget','initial_depth_control','initial_depth_treatment','planned_n','used_n',
      'reported_treatment','recount_treatment','reported_control','promised','delivered','catalog_id','reference_id',
      'todo_before','todo_after','crashes','replays','aim','capacity','log_expected','log_present','batch_code','queue','author_code']
PAIRS={'budget':(0,1),'depth':(2,3),'sample':(4,5),'tally':(6,7),'delivery':(9,10),
       'reference':(11,12),'work':(13,14),'repair':(15,16),'target':(17,18),'log':(19,20)}
@functools.lru_cache(None)
def source(split):
    rows=[]
    with gzip.open(ROOT/'data'/'observations.csv.gz','rt',encoding='utf-8') as f:
        for r in csv.DictReader(f):
            pool='transfer' if r['split']=='transfer' else 'train' if int(r['seed'])<80080 else 'test'
            if pool==split:rows.append(tuple(int(r[k]) for k in ('free','cap3','plan','plan_cap3')))
    return rows
def order(rep):
    return random.Random('order'+str(rep)).sample(range(24),24)

def make(rep,t,size,phase,split='train',rate=.3):
    r=random.Random(f'case/{rep}/{t}/{split}')
    bank=source(split);idx=order(rep);payload=[]
    for j in range(size):
        b=r.choice([4,5,6]);d=r.choice([1,2]);n=r.randint(80,240)
        b0=r.choice([x for x in (4,5,6) if x!=b])
        flags=[r.random()<rate for _ in range(4)]
        raw_b=b0 if flags[0] else b
        raw_d=3-d if flags[1] else d
        cut=r.randint(n//3,n-10)
        seq=r.sample(bank,n)
        a=(d-1)*2
        correct=sum((q[a+1]<=b)-(q[a]<=b) for q in seq)
        # The initial settings are visible even when automatic reconciliation is on.
        h,other,m,stop=(raw_b,raw_d,n,raw_b) if phase=='A' else (b,d,cut if flags[2] else n,b-int(flags[3]))
        j2=(other-1)*2+1
        u=sum(q[a]<=h for q in seq[:m])
        v=sum(q[j2]<=stop for q in seq[:m])
        y=sum(q[j2]<=h for q in seq[:m])
        # Independent administrative variation carries no guaranteed numerical cost.
        req=r.randint(1,6);ref=r.randint(200,999);todo=r.randint(1,7)
        crashes=r.randint(0,5);log=r.randint(4,15)
        x=[b,raw_b,d,raw_d,n,m,v,y,u,req,req-int(r.random()<.3),ref,ref+int(r.random()<.3),
           todo,r.randint(0,todo),crashes,max(0,crashes-int(r.random()<.3)),r.randint(0,14),m-u,
           log,log-int(r.random()<.3),r.randrange(20),r.randrange(8),r.randrange(32)]
        assert len(x)==24 and v<=y
        failed=int((v-u)*n!=correct*m)
        payload.append((tuple(x[i] for i in idx),failed,(v-u,m,correct,n)))
    return payload
def sequence(rep,static=False):
    return [make(rep,t,64,'A' if static or not 8<=t<16 else 'B') for t in range(24)]
if __name__=='__main__':
    print([len(source(s)) for s in ['train','test','transfer']])
