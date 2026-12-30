"""Finite checks of the three-input-alphabet examples. The 9-digit minimum
is checked by exhausting shorter words with a necessary coverage filter."""
from examples import solutions,inspect
from itertools import product
from pathlib import Path
import json
def exhaustive():
    out={}
    for n in range(1,10):
        count=0
        for w in product(range(3),repeat=n):
            r=0
            seen=set()
            for p in w[:-1]:
                seen.add((r,p))
                r=(2*p+r)//3
            if len(seen)==6 and solutions(w)==1:
                count+=1
        out[n]=count
    return out
def check(w):
    result=inspect(w)
    state=0; scenes=[]
    for p in map(int,w):
        scenes.append([state,p])
        state=(2*p+state)//3
    result['scenes']=scenes
    result['same_ends']=scenes[0]==scenes[-1]
    result['covers']=len(set(map(tuple,scenes[:-1])))==6
    return result
def main():
    cases=json.loads(Path('cases.json').read_text())
    print(json.dumps({'counts_by_length':exhaustive(),'examples':{key:check(w) for key,w in cases.items()}},indent=1))
if __name__=='__main__':main()
