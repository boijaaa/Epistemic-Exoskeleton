"""A controlled, simulated search for a route. No language model is involved.
The graph inputs and preference for a new segment are human-specified.
The success condition is measured after the walk, never used for decisions."""
import random,json,math
from collections import Counter
from pathlib import Path
def raw_graph():
    # Recorded adjacency, so no source image is required.
    g=[[] for _ in range(16)]
    for a,b in json.loads(Path(__file__).with_name('edges.json').read_text()):
        g[a].append(b)
        g[b].append(a)
    return [sorted(row) for row in g]
from graph_control import graph
N=50000
OLD=['Q3','K4','v11_union']
G={k:graph(k) for k in OLD+['Q4']}
G['pixels']=raw_graph()
def run(g,seed,prefer):
    rng=random.Random(seed)
    x=0
    seen=set()
    size=sum(map(len,g))//2
    for _ in range(size):
        options=g[x]
        if prefer:
            fresh=[y for y in options if (min(x,y),max(x,y)) not in seen]
            if fresh: options=fresh
        y=rng.choice(options)
        seen.add((min(x,y),max(x,y)))
        x=y
    return x==0 and len(seen)==size
def compare(old,prefer):
    rng=random.Random(730311)
    cnt={'Q4':Counter(),'pixels':Counter()}
    for _ in range(N):
        s=rng.getrandbits(64)
        g=rng.choice(old)
        switch=rng.randrange(len(old)+1)==0
        a=run(G[g],s,prefer)
        for key in cnt:
            b=run(G[key],s,prefer) if switch else a
            cnt[key][str(int(a))+str(int(b))]+=1
    results=[]
    for k,c in cnt.items():
        a=c['11']+c['10']; b=c['11']+c['01']
        results.append(dict(menu=old,extra=k,prefer=prefer,n=N,a=a,b=b,delta_pp=(b-a)*100/N,counts=dict(c)))
    return results
if __name__=='__main__':
    stats=[r for old in [OLD,OLD[:2]] for prefer in [False,True] for r in compare(old,prefer)]
    print(json.dumps(stats,indent=1))
