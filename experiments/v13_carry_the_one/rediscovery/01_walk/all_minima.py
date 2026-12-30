"""Exhaustive word search, not an LLM trial. Does not assume a closed walk."""
from collections import Counter
from itertools import product
import json
from check import check,run
def analyze():
    counts=[]
    types=Counter()
    examples={}
    solutions=[]
    for n in range(1,10):
        enough=0
        covered=0
        for xs in product(range(3),repeat=n):
            ys,scenes=run(xs,3,2)
            # If a scene is missing before the last digit, change its next carry
            # (states are reachable, and a different carry changes the next output).
            if len(set(scenes[:-1]))<6: continue
            covered+=1
            result=check(3,2,xs)
            # Both states reachable and distinguished, with initial label fixed:
            # no nontrivial equivalent state relabelling on two states.
            if result['match_count']!=1: continue
            enough+=1
            key='closed' if scenes[0]==scenes[-1] else 'open'
            types[key]+=1
            rec=dict(input=''.join(map(str,xs[::-1])),answer=''.join(map(str,ys[::-1])),start=scenes[0],end=scenes[-1],kind=key)
            examples.setdefault(key,rec)
            solutions.append(rec)
        counts.append(dict(length=n,tried=3**n,covered=covered,unique=enough))
    return dict(counts=counts,classes=types,examples=examples,solutions=solutions)
if __name__=='__main__':
    res=analyze()
    print(json.dumps(res,indent=1))
