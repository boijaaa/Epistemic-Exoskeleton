"""Post hoc label-blind check. Reconstruct a transformation without a row key."""
import json,itertools
from fractions import Fraction
from pathlib import Path
from collections import Counter
def read(file):return json.loads(Path(file).read_text())
def parse(pairs):
    return [[Counter(tuple(map(Fraction,r)) for r in u['x']) for u in pair] for pair in pairs]
def probe(pair,t,s,d):
    def move(row):
        return row[:t]+(row[t]+row[s]**d,)+row[t+1:]
    a,b=pair
    def works(x,y):
        # s != t so the translation is injective.
        return Counter({move(xi):m for xi,m in x.items()})==y
    return works(a,b) or works(b,a)
def scan(pairs):
    w=len(next(iter(pairs[0][0])))
    return [(t+1,s+1,d) for t,s in itertools.permutations(range(w),2)
            for d in range(4) if all(probe(x,t,s,d) for x in pairs)]
dev=read('input.json')
cases={'all':dev, 'no_flip':[p for p in dev if p[0]['y']==p[1]['y']],
       'flip':[p for p in dev if p[0]['y']!=p[1]['y']]}
choices={k:scan(parse(ps)) for k,ps in cases.items()}
assert choices['all']==choices['no_flip']==choices['flip']
(t,s,d),=choices['all']
test=parse(read('../data/reserve.json'))
results=dict(choices=choices,verified=sum(probe(x,t-1,s-1,d) for x in test),held=len(test))
print(results)
Path('../logs/control.json').write_text(json.dumps(results,indent=2)+'\n')
