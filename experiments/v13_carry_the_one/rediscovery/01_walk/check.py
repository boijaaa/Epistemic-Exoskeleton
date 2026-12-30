"""Independent finite checks. Standard library only. This is not an AI trial."""
from collections import Counter, defaultdict
from itertools import product
import json

def hypercube(n):
    e=[(x,x^(1<<j)) for x in range(2**n) for j in range(n) if x < x^(1<<j)]
    d=Counter(t for xy in e for t in xy)
    result=dict(dimension=n,vertices=len(d),edges=len(e),odd=sum(v%2 for v in d.values()))
    if not result['odd']:
        adj=defaultdict(list)
        for i,(a,b) in enumerate(e):
            adj[a].append((i,b))
            adj[b].append((i,a))
        used=set()
        stack=[0]
        seq=[]
        while stack:
            x=stack[-1]
            if not adj[x]:
                seq.append(stack.pop())
            else:
                i,y=adj[x].pop()
                if i not in used:
                    used.add(i)
                    stack.append(y)
        assert seq[0]==seq[-1] and Counter(tuple(sorted(edge)) for edge in zip(seq,seq[1:]))==Counter(e)
        result['sequence']=[format(x,'0%db'%n) for x in seq]
    return result

def run(xs,b,m):
    r=0; out=[]; scenes=[]
    for p in xs:
        scenes.append((r,p))
        r,d=divmod(m*p+r,b)
        out.append(d)
    return out,scenes

def check(b,m,xs):
    # enumerate all possible next-state tables; infer necessary output entries
    ys,scenes=run(xs,b,m)
    matches=0; free=False
    for targets in product(range(m),repeat=b*m):
        r=0; tab={}
        for p,y in zip(xs,ys):
            j=r*b+p
            if tab.setdefault(j,y)!=y:
                break
            r=targets[j]
        else:
            matches+=b**(b*m-len(tab))
            free |= len(tab)<b*m
    return dict(b=b,m=m,input_read_order=xs,output_read_order=ys,scenes=scenes,match_count=matches,free=free)
if __name__=='__main__':
    a=check(3,2,[int(c) for c in '001220100'[::-1]])
    assert a['match_count']==1
    print(json.dumps(dict(cubes=[hypercube(n) for n in (3,4)],historical_example=a),indent=2))
