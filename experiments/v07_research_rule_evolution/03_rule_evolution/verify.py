"""Separate observation-level verification with direct integer operations and replay of saved rules."""
import csv,json,random,hashlib,re,operator,itertools,statistics
from collections import Counter
from pathlib import Path
from world import ROOT,source,sequence,order
from learner import Inducer
from pilot import main as replay_ai
from extras import load
from run import write
OPS={'!=':operator.ne,'==':operator.eq,'>':operator.gt,'<':operator.lt}
def parse(s):
    out=[]
    for p in s.split('|') if s else []:
        z=re.fullmatch(r'x(\d+)([!=<>]+)x(\d+)',p)
        i,op,j=z.groups();out.append((int(i),OPS[op],int(j)))
    return out
def decide(state,x):
    return int(any(op(x[i],x[j]) for i,op,j in state))
def direct_xor_count(x,cross):
    delta,m,target,n=cross
    return int(delta*n!=target*m)
def main():
    for name in ('plan.sha256','extra.sha256'):
        for item in (ROOT/name).read_text().splitlines():
            digest,p=item.split()
            assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==digest
    assert [len(source(s)) for s in ('train','test','transfer')]==[9800,5602,5201]
    traj=load('rules'); online=load('online')
    stats=Counter()
    recheck=[]
    for rep in range(24):
        for env in ('ABA','AAA'):
            cfg=[a for a in traj if int(a['rep'])==rep and a['env']==env]
            obs=[a for a in online if int(a['rep'])==rep and a['env']==env and a['method']=='segment']
            assert len(cfg)==len(obs)==24
            stream=sequence(rep,static=env=='AAA')
            indices=[order(rep).index(j) for j in range(9)]
            for t,batch in enumerate(stream):
                state=parse(cfg[t-1]['clauses']) if t else []
                counts=Counter()
                for x,y,truth in batch:
                    raw=[x[index] for index in indices]
                    assert raw[5]==truth[1] and raw[4]==truth[3]
                    assert raw[6]-raw[8]==truth[0]
                    assert direct_xor_count(x,truth)==y
                    counts[decide(state,x),y]+=1
                    if not t or t in (8,16):stats['checked_boundary']+=1
                assert counts[1,0]==int(obs[t]['false_alarm']) and counts[0,1]==int(obs[t]['miss'])
                stats['rows']+=len(batch)
            for j,k in enumerate((7,15,23)):
                signal=cfg[k]['signals']
                assert signal==('sample tally' if env=='ABA' and k==15 else 'budget depth')
                assert int(cfg[k]['size'])==2
        # Verify equality of every clause support bit and direct scoring in one 64-report batch.
        sample=stream[0]
        a=Inducer()
        a.learn([r[0] for r in sample],[r[1] for r in sample])
        assert len(a.programs)==1104
        for idx,(i,j,k) in enumerate(a.programs):
            op=list(OPS.values())[[0,1,3,2][k]]
            assert sum(int(op(row[0][i],row[0][j]))<<m for m,row in enumerate(sample))==a.cover[idx]
            stats['formula_vectors']+=1
    for row in load('totals'):
        chosen=[a for a in online if a['env']==row['env'] and a['method']==row['method']]
        for k in ('n','bad','err','false_alarm','miss'):assert int(row[k])==sum(int(a[k]) for a in chosen)
    # No scheduled resets. Repeat the same 8 batches and change only the eventual labels.
    q=load('identical')
    for part in range(2):
        for rep in range(24):
            checkpoints=[a for a in q if int(a['rep'])==rep and int(a['repair'])==part and int(a['round']) in (8,16,24)]
            assert all(bool(int(r['active']))==(not part or j!=1) for j,r in enumerate(checkpoints))
            assert set(checkpoints[0]['clauses'].split('|'))==set(checkpoints[2]['clauses'].split('|'))
    assert sum(int(r['joint']) for r in load('matched'))==sum(int(r['n']) for r in load('matched'))
    print('Direct decision replay',dict(stats),flush=True)
    replay_ai()
    print('All checks passed.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    main()
