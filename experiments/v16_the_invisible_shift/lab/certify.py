"""Turn the observed test frequency order into overlapping blocks. Zero is reserved."""
import json
from pathlib import Path
root=Path(__file__).resolve().parents[1]
t=json.loads((root/'logs/pipeline.json').read_text())
pool=t['masks']['test']
counts=[sum(r['test']['policies']['learned']['picks'][i] for r in t['runs'] if r['mode']=='replay') for i in range(len(pool))]
u=0;blocks=[];trace=[]
for i in sorted(range(len(pool)),key=lambda i:-counts[i]):
    u |= pool[i]['mask']
    blocks.append([1+x for x in pool[i]['sites']])
    trace.append((i,counts[i],u.bit_count()))
    if u==65535:break
assert u==65535
m=len(blocks)
W=lambda row,p:len(row)-300*int(p in row)
cost=[[sum(W(v,p) for p in b) for v in blocks] for b in blocks]
assert all(row[r]<min(row[:r]+row[r+1:]) for r,row in enumerate(cost))
(root/'logs/rigid.json').write_text(json.dumps(dict(trace=trace,blocks=blocks,cost=cost),indent=2)+'\n')
prefix="""import Bridge
namespace Iut.Joint.Selected
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
def rows : ℕ := """+str(m)+"""
def block : ℕ → List ℕ
"""+''.join(f'  | {i} => {b}\n' for i,b in enumerate(blocks))
(root/'Selected.lean').write_text(prefix+(root/'lab/certificate.tail').read_text())
print(trace,cost)
