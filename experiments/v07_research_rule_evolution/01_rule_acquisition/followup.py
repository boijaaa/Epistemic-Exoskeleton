"""Exploratory, held-out selection across 243 direction policies. No fit on evaluation sets."""
from itertools import product
from multiprocessing import get_context
import json,os,hashlib,csv,gzip,sys
from collections import Counter
from pathlib import Path
from engine import SWAP, generate, start, stock, proposals, update, play, trace, streak
from run import compressed, OUT, WORKERS
POL=[''.join(z) for z in product('GSW',repeat=5)]
ALL=(1<<len(POL))-1
MASK={(k,a):sum(1<<j for j,s in enumerate(POL) if s[k-1]==a) for k in range(1,6) for a in 'GSW'}
def effective(m):
    if 'W' in m:
        return m[:m.index('W')+1]+'G'*(4-m.index('W'))
    return m

def search(node,truth):
    # Split policies into cohorts following the same history, stop if a witness appears.
    wins=[0]*7
    def step(node,last,streaklen,t,mask):
        if node is None:
            wins[t]|=mask
            return
        if t==6:return
        p=proposals(node[3],*node[:3],False)
        if last is None:
            lo=mask if p[3]=='L' else 0
        else:
            lo=mask&(MASK[streaklen,'S' if last=='L' else 'W'] | (MASK[streaklen,'G'] if p[3]=='L' else 0))
        for d,sub in (('L',lo),('H',mask^lo)):
            if not sub: continue
            x=p[int(d=='H')][0]
            new=update(node,x,truth>>x&1,tuple(q for q in node[3] if q!=x))
            step(new,d,streaklen+1 if last==d else 1,t+1,sub)
    step(node,None,0,0,ALL)
    assert sum(wins)==sum(set(wins)) and sum(wins)<=ALL
    return wins[1:]

def select_worker(seed):
    rows=[]
    for table,group,truth,first,pool in generate('follow',seed):
        if group=='monotone':continue
        root,initial=start(truth,first,pool)
        if root is None:continue
        wins=search(root,truth)
        rows.append([seed,table]+[format(x,'x') for x in wins])
    return rows

def choose():
    count=[[[0]*len(POL) for _ in range(5)] for b in (4,5,6)]
    cost=[0]*len(POL); n=0
    ctx=get_context('fork' if sys.platform.startswith('linux') else 'spawn')
    with ctx.Pool(WORKERS) as p, compressed(OUT/'discovery.csv.gz') as f:
        f.writerow(['seed','table']+['win'+str(i) for i in range(1,7)])
        for i,rows in enumerate(p.imap(select_worker,range(50000,50128))):
            f.writerows(rows)
            n+=len(rows)
            if i%32==31:print('discovery',i+1,flush=True)
            for row in rows:
                masks=[int(s,16) for s in row[2:]]
                win4=sum(masks[:4]); win5=win4|masks[4]; win6=win5|masks[5]
                for j in range(len(POL)):
                    q=next((t for t,x in enumerate(masks,1) if x>>j & 1),6)
                    cost[j]+=q
                    for k,bits in enumerate([win4,win5,win6]):
                        if bits>>j & 1:
                            count[k][0][j]+=1
                            count[k][i//32+1][j]+=1
    def pick(scores):
        return POL[min(range(len(POL)),key=lambda j:(-scores[j],5-POL[j].count('G'),j))]
    top={str(k+4):[pick(v) for v in blocks] for k,blocks in enumerate(count)}
    with (OUT/'discovery_scores.csv').open('w',newline='') as f:
        c=csv.writer(f,lineterminator='\n')
        c.writerow(['policy','effective','n','queries6','hits4','hits5','hits6'])
        for j,z in enumerate(POL):c.writerow([z,effective(z),n,cost[j],*(v[0][j] for v in count)])
    res={'chosen_and_four_blocks':top,'discovery_cases':n,'nominal_queries':sum(cost)}
    (OUT/'discovered.json').write_text(json.dumps(res,indent=2)+'\n')
    return top

def perform(rule,node,truth):
    h=()
    while node and len(h)<6:
        p=proposals(node[3],*node[:3],False)
        cmd=rule[streak(h)-1] if h else 'G'
        d=p[3] if cmd=='G' else (h[-1][0] if cmd=='S' else SWAP[h[-1][0]])
        x=p[int(d=='H')][0];bit=truth>>x&1
        node=update(node,x,bit,tuple(q for q in node[3] if q!=x))
        h+=((d,x,bit),)
    return len(h) if not node else 7,trace(h)
def test_worker(args):
    split,seed,rules=args
    rows=[]
    for table,group,truth,first,pool in generate(split,seed):
        if group=='monotone':continue
        root,initial=start(truth,first,pool)
        if root is None:continue
        results={r:perform(r,root,truth) for r in dict.fromkeys(rules)}
        if seed%128==0:
            _,scores,_,_=play(truth,first,pool,['free','cap3'])
            for r,p in zip(rules[:2],('free','cap3')):
                assert results[r][1]==trace(scores[p][1])
        rows.append([split,seed,table,group]+[results[r][0] for r in rules]+[results[r][1] for r in rules])
    return rows
def main():
    assert hashlib.sha256(Path('FOLLOWUP.md').read_bytes()).hexdigest()==Path('followup.sha256').read_text().split()[0]
    stock()
    top=choose()
    rules=['GGGGG','GGWGG']+[top[str(i)][0] for i in (4,5,6)]
    jobs=[('test',s,rules) for s in range(60000,60128)]+[('transfer',s,rules) for s in range(70000,78192)]
    names=['free','cap3','learn4','learn5','learn6']
    ctx=get_context('fork' if sys.platform.startswith('linux') else 'spawn')
    with ctx.Pool(WORKERS) as p, compressed(OUT/'followup.csv.gz') as f:
        f.writerow(['split','seed','table','group']+names+['trace_'+name for name in names])
        for rows in p.imap(test_worker,jobs,chunksize=4):
            f.writerows(rows)
    print('verified reference paths for sample seeds; followup complete')
if __name__=='__main__':main()
