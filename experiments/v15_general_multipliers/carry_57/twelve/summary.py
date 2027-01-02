"""Audit coverage and counts, without relying on elapsed times."""
from pathlib import Path
import re
from collections import Counter
p=Path(__file__).parent
def read(paths):
    parsed={}
    witnesses={}
    for path in paths:
        for s in path.read_text().splitlines():
            t=s.split()
            if s.startswith('Core '):
                i=int(t[1]);assert i not in parsed
                parsed[i]=tuple(map(int,t[3:12:2]))
            if s.startswith('code '):
                i=int(t[1]);assert i not in witnesses
                witnesses[i]=(int(t[3]),int(t[4]),int(t[6]))
            assert 'FOUND' not in s
    return parsed,witnesses
def stats(name,table,witnesses,Ids):
    assert set(table)==set(Ids)==set(witnesses)
    print(name,len(table),'systems')
    print('vertices, connected pairs, edges, triangles', [sum(t[j] for t in table.values()) for j in range(1,5)])
    print('admissible rows per system, min/max', min(t[1] for t in table.values()),max(t[1] for t in table.values()))
    print('two-block covers, uncovered, empty',sum(x>0 for x,y,_ in witnesses.values()),
        sum(x==0 and table[i][1]>0 for i,(x,y,_) in witnesses.items()),sum(t[1]==0 for t in table.values()))
    print('number with failed complete bipartite check (nonempty only)',
          sum(a<0 and table[i][1]>0 for i,(_,_,a) in witnesses.items()))
    assert all(t[-1]==0 for t in table.values())
q=p/'shifts'
tab,w=read(sorted(q.glob('pairs*.log')))
assert tab==read([q/'walkfull.log'])[0]
stats('shifts',tab,w,range(499))
tab,w=read(sorted(p.glob('extra*.log')))
n=len([s for s in (p/'extra.txt').read_text().splitlines() if s.startswith('#')])
stats('additional inputs',tab,w,range(1,n+1))
