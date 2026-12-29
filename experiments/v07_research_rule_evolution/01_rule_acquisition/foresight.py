"""An exploratory test of two-step planning. Only two proposed first actions are compared."""
import csv,gzip,hashlib,sys
from multiprocessing import get_context
from engine import *
from run import OUT,WORKERS,compressed

def score(node,x):
    o,z,left,pool=node; vs=stock()[1]
    rest=tuple(i for i in pool if i!=x)
    gained=0
    for b in (0,1):
        branch=left&vs[x] if b else left&~vs[x]
        if not branch:continue
        nextnode=update(node,x,b,rest)
        if nextnode is None:
            gained+=branch.bit_count()
        else:
            a,c,n,_=proposals(rest,*nextnode[:3],False)
            assert n==branch.bit_count()
            gained+=max(a[1],c[1])
    assert 0<=gained<=left.bit_count()
    return gained

def episode(root,truth):
    cache={};look={}
    results=[]
    for name in ['free','cap3','plan','plan_cap3','split']:
        node=root;h=();interventions=0
        while node is not None and len(h)<6:
            key=node[:2]
            if key not in cache: cache[key]=proposals(node[3],*node[:3],False)
            L,H,n,g=cache[key]
            d=g
            if name.startswith('plan') and h and n and len(h)<5 and L[0]!=H[0]:
                if key not in look:
                    look[key]=score(node,L[0]),score(node,H[0])
                lo,hi=look[key]
                d='L' if lo>hi else 'H' if hi>lo else g
            active=name in ('cap3','plan_cap3','split') and h and streak(h)>=3 and d==h[-1][0]
            if active:
                d=SWAP[d];interventions+=1
            if active and name=='split':
                V=stock()[1]; l=node[2]
                x=max(node[3],key=lambda x:-abs(n-2*(l & V[x]).bit_count()))
            else:x=(H if d=='H' else L)[0]
            b=truth>>x&1
            node=update(node,x,b,tuple(q for q in node[3] if q!=x))
            h+=((d,x,b),)
        results.append((len(h) if node is None else 7,trace(h),interventions))
    return results

def task(args):
    split,seed=args
    out=[]
    for table,group,truth,first,pool in generate(split,seed):
        if group=='monotone':continue
        root,initial=start(truth,first,pool)
        if root is None: continue
        r=episode(root,truth)
        if seed%64==0:
            _,s,_,_=play(truth,first,pool,['free','cap3'])
            for j,k in enumerate(('free','cap3')):
                assert r[j][1]==trace(s[k][1])
        out.append([split,seed,table,group]+[v for z in zip(*r) for v in z])
    return out

def main():
    assert hashlib.sha256(open('LOOKAHEAD.md','rb').read()).hexdigest()==open('lookahead.sha256').read().split()[0]
    stock()
    names=['free','cap3','plan','plan_cap3','split_info']
    jobs=[('test',s) for s in range(80000,80128)]+[('transfer',s) for s in range(90000,98192)]
    ctx=get_context('fork' if sys.platform.startswith('linux') else 'spawn')
    with ctx.Pool(WORKERS) as p, compressed(OUT/'foresight.csv.gz') as f:
        f.writerow(['split','seed','table','group']+names+['trace_'+name for name in names]+['switches_'+name for name in names])
        for rows in p.imap(task,jobs,chunksize=2):f.writerows(rows)
    print('finished')
if __name__=='__main__':main()
