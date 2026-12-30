"""Reconstruct u15 Q3. Finite certificate per base, not a general Lean proof."""
from collections import defaultdict,Counter
import json
def circuit(m,b):
    h={r:((b-1)*r+m-1)//m for r in range(m-1)}
    rows=[[p for p in range(b) if p!=h.get(r)] for r in range(m)]
    stack=[(0,None)]; rev=[]
    while stack:
        r=stack[-1][0]
        if rows[r]:
            p=rows[r].pop()
            stack.append(((m*p+r)//b,(r,p)))
        else:
            e=stack.pop()[1]
            if e is not None: rev.append(e)
    tour=rev[::-1]
    assert len(tour)==len(set(tour))==b*m-m+1
    assert tour[0][0]==0
    for (r,p),(s,q) in zip(tour,tour[1:]+tour[:1]):
        assert (m*p+r)//b==s
    used=set(); xs=[]
    for r,p in tour:
        if r in h:
            xs.extend([h[r]]*(1+(r not in used)))
            used.add(r)
        xs.append(p)
    xs.append(0)
    assert len(xs)==m*b+(m-1)*(b-1)+1
    r=0; scenes=[];ys=[];following=defaultdict(set)
    for p in xs:
        scenes.append((r,p))
        r,y=divmod(m*p+r,b)
        ys.append(y)
    assert len(set(scenes[:-1]))==b*m
    for e,q in zip(scenes,xs[1:]):following[e].add(q)
    # Every column distinguishes all m states, so candidate hidden states are
    # permutations of the true ones per digit. For m-1 rows, all digits have
    # the same predecessor. Determinism forces agreement on these rows, so
    # it forces agreement on the last row, too.
    for p in range(b):
        assert len({(m*p+r)%b for r in range(m)})==m
    for r,p in h.items():
        assert (m*p+r)//b==r and following[r,p]==set(range(b))
    return dict(m=m,b=b,length=len(xs),input_read_order=xs,output_read_order=ys)
if __name__=='__main__':
    tests=[circuit(m,b) for m in (3,4) for b in range(m+1,61)]
    print(json.dumps(tests))
