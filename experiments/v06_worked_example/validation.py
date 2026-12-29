"""Fresh one-shot training runs. First 256 arithmetic examples excluded for add and sub."""
from worked import TASKS, OUT, classic_sample, v5, block
from collections import defaultdict
def main():
    samples=[];used={classic_sample('add',i)[0][0] for i in range(256)}
    i=12000
    while len(samples)<1024:
        t=classic_sample('add',i)[0][0]
        if t not in used:samples.append(i);used.add(t)
        i+=1
    rows=[]
    for task in TASKS:
        ids=samples if task!='neg' else list(range(20000,20000+4096))
        def sample(i):
            if task!='neg':return classic_sample(task,i)
            w=(i-20000)%256
            return ([w],[x for x in range(256) if x!=w])
        for j in range(0,len(ids),64):
            seeds=ids[j:j+64]
            rows.extend(r for r in block(task,list(map(sample,seeds)),seeds,1) if r['mode'] in ['answer','worked'])
    grouped=defaultdict(list)
    for r in rows:grouped[r['task'],r['learner'],r['mode']].append(r)
    agg=[]
    for (task,learner,mode),rs in grouped.items():
        hits=sum(r['word_hits'] for r in rs);n=sum(r['tests'] for r in rs)
        a=dict(task=task,mode=mode,learner=learner,examples=len(set(r['first_example'] for r in rs)),
            seeds=len(rs),hits=hits,n=n,word=hits/n,ge80_sets=sum(r['ge80'] for r in rs))
        agg.append(a)
        if learner!='lookup':print(a)
    v5.v4.save_csv(OUT/'validation.csv',agg)
    v5.v4.save_csv(OUT/'validation_trials.csv',rows)
if __name__=='__main__':main()
