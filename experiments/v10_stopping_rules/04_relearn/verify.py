"""Separate replay of rule 255 and its deletion. Shares only inputs with the simulator."""
from experiment import build,ROOT,OUT
import csv,json,collections
def verify(ok):
    if not ok:raise ValueError('validation failed')
def read(name):
    with (OUT/(name+'.csv')).open() as f:return list(csv.DictReader(f))
def replay(data,allow):
    stops=collections.defaultdict(float)
    asks=collections.defaultdict(float)
    counts=[[0]*8 for _ in range(5)]
    for trial in data:
        ids=trial.states
        idx=0
        while idx+1<len(ids) and asks[ids[idx]]>stops[ids[idx]]+1e-12:
            a,b=ids[idx],ids[idx+1]
            v=stops[b] if idx+2==len(ids) else max(stops[b],asks[b])
            asks[a]+=.4*(.9*v-.1-asks[a])
            idx+=1
        reward=1 if trial.labels==trial.proposals[idx] else -2
        final=ids[idx]; first=ids[0]
        stops[final]+=.4*(reward-stops[final])
        if allow or idx==0:
            old_reward=1 if trial.labels==trial.proposals[0] else -2
            stops[first]+=.4*(old_reward-stops[first])
        a=counts[trial.phase]
        for j,val in enumerate([1,trial.exact[idx],idx,idx>0,reward,allow or idx==0,allow and idx>0,0]):
            a[j]+=val
    return counts
def main():
    patches=read('E');verify(len(patches)==649)
    verify(patches[255]['program']=="('first', 'H', 'O', 1, -2, 0, 0.4)")
    for table in ['pair_scores','fresh_scores']:
        scores=read(table)
        for price in [2,3]:
            values=[int(r['signal40'])-price*int(r['questions']) for r in scores]
            verify(values.count(max(values))==1 and values.index(max(values))==255)
    verify([float(r['first_stop']) for r in read('twins') if r['id']=='255']==[.4,-.8])
    records=read('episodes')
    verify([list(r.values())[4:] for r in records if r['method']=='A']==[list(r.values())[4:] for r in records if r['method']=='B'])
    verify([list(r.values())[4:] for r in records if r['method']=='E']==[list(r.values())[4:] for r in records if r['method']=='F'])
    by={(r['task'],int(r['seed']),r['mode'],int(r['phase'])):r for r in read('ablation')}
    for task in ['source','unseen','poly','poly_rev']:
        for seed in range(1000,1032):
            d=build(seed,task)
            if task.startswith('poly'):
                verify(all(all((v==t.labels)==ok for v,ok in zip(t.proposals,t.exact)) for t in d))
            for name in ['intact','block']:
                for j,stats in enumerate(replay(d,name=='intact')):
                    row=by[task,seed,name,j]
                    verify([int(row[k]) for k in ('n','correct','queries','opened','signal','writes','past')]==stats[:7])
    print('Matched 4 tasks x 32 runs x 5 periods x 2 interventions. Both independent rankings and observed updates verified.')
if __name__=='__main__':main()
