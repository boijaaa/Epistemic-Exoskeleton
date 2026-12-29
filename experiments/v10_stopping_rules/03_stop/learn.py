"""A deterministic decision-tree experiment. Standard library, Python 3.10+."""
from functools import lru_cache
from itertools import combinations
from collections import Counter
from pathlib import Path
from math import lcm
import json,csv,hashlib
from dataclasses import dataclass
from upstream import engine as ee, bits as ak, mono, impostor
root=Path(__file__).resolve().parent
out=root/'results'
def check(b,msg='failed check'):
    if not b: raise RuntimeError(msg)
for name,blob in zip(['bits','mono','engine','impostor'],['b44d924fa2b9d21e52e8730fae69e8f47eb537ef','6e0297a5bb1a448f83c57d535a28bead9385909a','a04923d91c8c485ad1402034a351006066af7ff3','f32691cbeff04bfe6b167c6d50c9710822150412']):
    raw=(root/'upstream'/(name+'.py')).read_bytes()
    check(hashlib.sha1(b'blob %d\0'%len(raw)+raw).hexdigest()==blob,name)
N=range(256)
sig=[int(c=='-') for c in ''.join((root/'polynomial.txt').read_text().split())]
rows=tuple(sig[n%16]+2*sig[n//16*16]+4*(n%8)+32*(n//16%8) for n in N)
anchors={n:sig[n] for n in N if not n%16 or not n//16}
base={rows[n]:y for n,y in anchors.items()}
pool=[n for n in N if n not in anchors]
rank=sorted(pool,key=lambda n:-mono.score(rows[n],base))
check(len(base)==31 and len(set(rows))==256)
ak.Q=range(256)
H=8
# Each action has cost 1/40. Correct rule +1, wrong rule -2, defer 0.
# Hypotheses are bit columns indexed by the 8-bit input, not by polynomial exponent.
@lru_cache(None)
def dictionary(t):
    idx=ee.search(t)
    m=idx.consistent(list(base),list(base.values()))
    items=[idx.items[j] for j in ak.members(m)]
    masks=[sum(((v>>rows[n])&1)<<j for j,(v,*_) in enumerate(items)) for n in N]
    return items,masks
@lru_cache(None)
def fit(t,seen):
    items,ak.M=dictionary(t)
    s=(1<<len(items))-1
    for n,y,repeat in seen:
        if y>=0:s=ak.keep(s,n,y)
    return s
@lru_cache(None)
def propose(seen):
    obs={**base,**{rows[n]:y for n,y,_ in seen if y>=0}}
    *_,logs=ee.failures(list(obs),list(obs.values()))
    return ee.induce(tuple(logs))[1]
# Monotonicity obstruction count for the common 31 and additional observations.
# v0.8 fewest uses exactly 32 rows. Compare this extension with it below.
def obstruction(obs):
    match={}
    def pair(i,visited):
        for j in obs:
            if obs[j]==0 and mono.below(i,j) and j not in visited:
                visited.add(j)
                if j not in match or pair(match[j],visited):
                    match[j]=i
                    return True
        return False
    return sum(pair(i,set()) for i,v in obs.items() if v==1)
START=('',())
MOVES=('split','audit','repeat','expand','reset')
@lru_cache(None)
def options(state):
    t,seen=state
    s=fit(t,seen)
    items,ak.M=dictionary(t)
    used=set(anchors).union(n for n,_,_ in seen)
    choices={}
    if s.bit_count()>1:
        q=ak.choose(s,len(seen)%2,(True,True),used)
        if ak.balance(s,q): choices['split']=q
    # Static comparison score against the 31 shared anchors. Only consensus points.
    for q in rank:
        if q not in used and not ak.balance(s,q):
            choices['audit']=q
            break
    # Independent check of a previous observation with most order violations.
    obs={**base,**{rows[n]:y for n,y,_ in seen if y>=0}}
    prev=[(n,y) for n,y,r in seen if not r]
    def conflicts(pair):
        n,y=pair
        if y<0:return len(obs)+1
        return sum(y!=v and (mono.below(x,rows[n]) if v else mono.below(rows[n],x)) for x,v in obs.items())
    if prev:choices['repeat']=max(prev,key=conflicts)[0]
    if not t and obstruction(obs)>0:
        op=propose(seen)
        if op:choices['expand']=op
    if seen or t:choices['reset']=None
    return choices
def predict(state):
    t,seen=state
    s=fit(t,seen)
    return dictionary(t)[0][(s&-s).bit_length()-1] if s else None
def update(state,a,q,y):
    t,seen=state
    if a=='expand':return (q,seen)
    if a=='reset':return START
    if a=='repeat':
        return t,tuple((n,y,1) if n==q else (n,z,r) for n,z,r in seen)
    return t,seen+((q,y,0),)
def col(fn):return sum(int(bool(fn(x)))<<x for x in N)
OR=col(lambda x:x&3)
XOR=col(lambda x:x%4 in (1,2))
def aug(bits):return col(lambda x:(x&3) or (x&bits)==bits)
A=[OR]+[aug((1<<i)|(1<<j)) for i in range(2,5) for j in range(5,8)]
@dataclass(frozen=True)
class World:
    kind:str
    end:int
    faults:tuple=()
    change:int=0
    start:int=0
    hidden:bool=False
    shared:bool=False
    def observe(self,n,clock,independent):
        x=rows[n]
        if self.hidden and x%4==3:return -1
        target=self.start if clock<self.change else self.end
        return ((target>>x)&1)^int(n in self.faults and (not independent or self.shared))
def worlds(split):
    # Labels are for reporting & balancing cohorts only.
    result=[]
    def add(kind,w):result.append(w)
    if split in ('train','test'):
        train=split=='train'
        singles=(0,1,3,5) if train else (2,4,6)
        doubles=[ij for j,ij in enumerate(combinations(range(7),2)) if (j%2==0)==train]
        for a in A:
            add('A',World('A',a))
            for i in singles:add('C',World('C',a,(rank[i],)))
            for i,j in doubles:add('D',World('D',a,(rank[i],rank[j])))
        add('B',World('B',XOR))
        for k in ((1,3) if train else (2,4)):
            add('E',World('E',XOR,change=k,start=OR))
        for z in (OR,XOR):add('F',World('F',z,hidden=True))
    elif split=='stress':
        for i,j,k in combinations(range(2,8),3):
            if i<=4<k:add('A3',World('A3',aug((1<<i)|(1<<j)|(1<<k))))
        for i in range(2,8):
            bit=1 if i>=5 else 2
            add('B2',World('B2',col(lambda x:(x&3) and not (x&bit and x&(1<<i)))))
        for a in A:
            add('D_shared',World('D_shared',a,tuple(rank[:2]),shared=True))
        for k in (5,6,7):add('E_late',World('E_late',XOR,change=k,start=OR))
        for k in range(1,8):add('E_back',World('E_back',OR,change=k,start=XOR))
    for w in result:
        for q,y in anchors.items():
            check(w.observe(q,0,False)==y==w.observe(q,H,True),'unequal anchors')
    return result
def reward(p,w):return 40 if p[0]==w.end else -80
# Empirical history-tree search. Only the measurement result (-1,0,1) branches the policy.
# No test instance, hidden rule, class label or future change time is stored in a node.
def train(samples,moves=MOVES,hold=True,horizon=H,unique=False,force=False):
    counts=Counter(w.kind for w in samples)
    mass=lcm(*counts.values())
    weights=[mass//counts[w.kind] for w in samples]
    @lru_cache(None)
    def dp(state,clock,ids):
        wsum=sum(weights[i] for i in ids)
        p=predict(state)
        best=(0,('hold',{})) if hold else (-1000*wsum,('fail',{}))
        if p and (not unique or fit(*state).bit_count()==1):
            val=sum(weights[i]*reward(p,samples[i]) for i in ids)
            if val>best[0]:best=val,('answer',{})
        if clock==horizon or best[0]==40*wsum:return best
        forced=force and clock<2
        if forced:best=(-1000*wsum,('fail',{}))
        opts=options(state)
        for a in (('audit',) if forced else moves):
            if a not in opts:continue
            q=opts[a]
            branches={}
            for i in ids:
                y=samples[i].observe(q,clock,a=='repeat') if a in ('audit','split','repeat') else None
                branches.setdefault(y,[]).append(i)
            value=-wsum
            tree={}
            for y,group in branches.items():
                score,node=dp(update(state,a,q,y),clock+1,tuple(group))
                tree[str(y)]=node
                value+=score
            if value>best[0]:best=value,(a,tree)
        return best
    score,tree=dp(START,0,tuple(range(len(samples))))
    size=dp.cache_info().currsize
    dp.cache_clear()
    return tree,round(score/(40*sum(weights)),6),size
def silent_pair():
    return [World('F',OR),World('F',XOR,tuple(n for n in pool if rows[n]%4==3),shared=True)]
def evaluate(policy,w,tree=None):
    state=START
    path=[]
    missing=False
    continuing=False
    for clock in range(H+1):
        p=predict(state)
        opts=options(state)
        if tree is not None:
            a,sub=tree
            if policy=='continue' and (continuing or a=='answer'):
                continuing=True
                a='split' if 'split' in opts and clock<H else ('answer' if p else 'hold')
        elif policy=='balance':
            a='split' if 'split' in opts and clock<H else 'answer'
        elif policy in ('early','early_repeat'):
            if clock==0:a='audit'
            elif clock==1 and policy=='early_repeat':a='repeat'
            elif clock<H and 'expand' in opts:a='expand'
            elif clock<H and 'split' in opts:a='split'
            else:a='answer' if p else 'hold'
        elif policy=='constant':a='answer'
        elif policy=='hold_all':a='hold'
        if a in ('answer','hold','fail'):
            if a=='answer':check(p is not None)
            if a=='fail':a='hold'
            break
        check(clock<H and a in opts,('invalid move',policy,w,a))
        q=opts[a]
        y=w.observe(q,clock,a=='repeat') if a in ('split','audit','repeat') else None
        new=update(state,a,q,y)
        path.append((a,q,y,fit(*state).bit_count(),fit(*new).bit_count()))
        state=new
        if tree is not None and not continuing:
            if str(y) not in sub:
                missing=True
                tree=('hold',{})
            else:tree=sub[str(y)]
    ok=a=='answer' and p[0]==w.end
    wrong=a=='answer' and not ok
    return dict(group=w.kind,policy=policy,decision=a,correct=int(ok),wrong=int(wrong),
                defer=int(a=='hold'),unseen=int(missing),steps=len(path),
                measurements=sum(r[0] in ('audit','repeat','split') for r in path),
                exposed=len({q for a,q,y,b,e in path if a in ('audit','split') and q in w.faults}),
                reward=round(int(ok)-2*int(wrong)-len(path)/40,4),
                final_candidates=fit(*state).bit_count(),expression=p[1] if a=='answer' else '',
                errors=(p[0]^w.end).bit_count() if a=='answer' else '',
                trace=json.dumps(path,separators=(',',':')))
def write(name,rows_):
    with (out/name).open('w',newline='',encoding='utf-8') as f:
        wr=csv.DictWriter(f,fieldnames=list(rows_[0]),lineterminator='\n')
        wr.writeheader()
        wr.writerows(rows_)
def witness_checks():
    # These are the source's fixed-size v0.8 checks on 31 anchors plus one report.
    def check32(d):
        sets=[{j for j in range(8) if x>>j&1} for x in d]
        check(len(d)==32 and impostor.fewest(sets,list(d.values()))==obstruction(d))
    for n in pool:
        for y in range(2):
            check32({**base,rows[n]:y})
    counts=Counter()
    for i,j in combinations(rank[:7],2):
        d={**base,rows[i]:0,rows[j]:0}
        check(obstruction(d)==2)
        for q in list(d):
            sub={x:y for x,y in d.items() if x!=q}
            check32(sub)
            check(obstruction(sub)>=1)
            counts['one_left_out']+=1
        check(obstruction(base)==0)
        counts['pairs']+=1
    for pair in [[w for w in worlds('test') if w.kind=='F'],silent_pair()]:
        u,v=pair
        check(u.end!=v.end and all(u.observe(q,k,b)==v.observe(q,k,b) for q in N for k in range(H+1) for b in (0,1)))
    return counts
def main():
    out.mkdir(exist_ok=True)
    print('witness',witness_checks(),flush=True)
    trainset=worlds('train')
    alt=[w for w in trainset if w.kind!='F']+silent_pair()
    # Sensitivity: extend the last possible switch during training. No test labels in training.
    late=trainset+[World('E',XOR,change=5,start=OR)]
    policies={k:None for k in ['constant','balance','early','early_repeat','hold_all']}
    info={}
    for name,training,allowed in [('learned',trainset,MOVES),('unique',trainset,MOVES),('no_repeat',trainset,tuple(a for a in MOVES if a!='repeat')),
            ('no_audit',trainset,tuple(a for a in MOVES if a!='audit')),
            ('no_expand',trainset,tuple(a for a in MOVES if a!='expand')),
            ('late_train',late,MOVES),('silent_train',alt,MOVES)]:
        tree,score,nodes=train(training,moves=allowed,unique=name=="unique")
        print(name,score,nodes,tree[0],flush=True)
        policies[name]=tree
        info[name]=dict(score=score,nodes=nodes,tree=tree)
    policies['continue']=policies['learned']
    detail=[];summary=[]
    for split,ds in [('train',trainset),('test',worlds('test')),('stress',worlds('stress')),('silent',silent_pair())]:
        for name,tree in policies.items():
            batch=[]
            for i,w in enumerate(ds):
                row=dict(split=split,id=i,truth=hex(w.end),faults=' '.join(map(str,w.faults)),switch_after=w.change,
                         **evaluate(name,w,tree))
                batch.append(row)
                detail.append(row)
            if split in ('test','silent'):
                twins=[r for r in batch if r['group']=='F']
                check(len({(r['trace'],r['decision'],r['expression']) for r in twins})==1)
            for kind in sorted({r['group'] for r in batch}):
                group=[r for r in batch if r['group']==kind]
                row=dict(split=split,policy=name,group=kind,n=len(group))
                for key in ('correct','wrong','defer','unseen'):row[key]=sum(r[key] for r in group)
                for key in ('steps','measurements','reward'):row[key]=round(sum(r[key] for r in group)/len(group),6)
                summary.append(row)
    forced_ds=[World('A',a) for a in A]+[World('B',XOR)]+[World('C',a,(q,)) for a in A for q in rank[:2]]+[World('D',a,tuple(rank[:2])) for a in A]+[w for w in trainset if w.kind in 'EF']
    forced_out=[]
    for k,allows in [('paired',MOVES),('paired_no_repeat',tuple(m for m in MOVES if m!='repeat'))]:
        tree,v,n=train(forced_ds,moves=allows,force=True)
        info[k]=dict(score=v,nodes=n,tree=tree)
        for i,w in enumerate(forced_ds+[World('D_shared',a,tuple(rank[:2]),shared=True) for a in A]):
            res=evaluate(k,w,tree)
            check([x[1] for x in json.loads(res['trace'])[:2]]==rank[:2])
            if w.kind in ('C','D','D_shared'):check(res['exposed']==len(w.faults))
            forced_out.append(dict(id=i,truth=hex(w.end),faults=' '.join(map(str,w.faults)),switch_after=w.change,**res))
    write('forced.csv',forced_out)
    (out/'policies.json').write_text(json.dumps(info,indent=2)+'\n')
    write('episodes.csv',detail)
    write('summary.csv',summary)
    for name in policies:
        for split in ['test','stress','silent']:
            g=[r for r in summary if r['split']==split and r['policy']==name]
            if split=='test' or name in ('learned','silent_train','late_train','unique','continue'):
                print(name,split,round(sum(r['reward'] for r in g)/len(g),4),
                      ' '.join('%s:%d/%d/%d(%d)'%(r['group'],r['correct'],r['wrong'],r['defer'],r['unseen']) for r in g))
if __name__=='__main__':main()
