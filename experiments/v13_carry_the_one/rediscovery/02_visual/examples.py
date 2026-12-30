"""Audit examples for b=3, m=2 under the stated constraints, in processing order."""
from itertools import product
from collections import Counter
import json
def run(w,b=3,m=2):
    state=0
    y=[]
    for a in w:
        state,digit=divmod(m*a+state,b)
        y.append(digit)
    return tuple(y)
def solutions(w,b=3,m=2):
    # A key in the table consists of (current memory, input). Count every possible
    # next-state table, filling in as many output entries as the example forces.
    y=run(w,b,m)
    matches=0
    for t in product(range(m),repeat=m*b):
        state=0; tab={}
        for digit,target in zip(w,y):
            k=state*b+digit
            if tab.setdefault(k,target)!=target:break
            state=t[k]
        else:
            matches+=b**(m*b-len(tab))
    return matches
def inspect(s):
    w=tuple(map(int,s))
    y=''.join(map(str,run(w)))
    return dict(input_read_order=s,output_read_order=y,consistent_tables=solutions(w))
if __name__=='__main__':
    import sys
    print(json.dumps([inspect(x) for x in sys.argv[1:]],ensure_ascii=False,indent=1))
