"""Wall at m. Clocks from nearest to farthest, left from index 2m-2."""
from itertools import product
from functools import lru_cache
def step(s):
    return ''.join(str(int(x)-1 if x!='0' else 1+((s[i-1]=='0') != (s[i+1]=='0')))
                   for i,x in enumerate(s[1:-1],1))
@lru_cache(None)
def images(s):
    # Embed the word left-to-right in physical space; the two unknown
    # leftmost clocks are arbitrary. Extra 3 clocks on the left can be
    # fixed to 111 as the seven-step dependence radius is only 4.
    result=set()
    for pair in product('012',repeat=2):
        row='111'+''.join(pair)+s[::-1]+'000112200112'
        for _ in range(7):
            row=step(row)
        result.add(row[:len(s)][::-1])
    return result

def reach(g,u):
    seen={u}
    q=[u]
    for s in q:
        for t in g[s]-seen:
            seen.add(t)
            q.append(t)
    return seen

def grow(g):
    h={}
    for (i,s),targets in g.items():
        for a in '012':
            out=images(s+a)
            h[(i,s+a)]={(j,t+b) for j,t in targets for b in '012' if t+b in out}
    seen={x:reach(h,x) for x in h}
    return {x:{y for y in targets if x in seen[y]} for x,targets in h.items()
            if any(x in seen[y] for y in targets)}

def check():
    pat='21211'
    g={(i,s):{((i+1)%5,pat[(i+1)%5])} for i,s in enumerate(pat)}
    for width in range(2,29):
        g=grow(g)
    assert len(g)==53 and sum(map(len,g.values()))==71
    start=min(g)
    assert start[0]==0
    phase={start:0}
    q=[start]
    for x in q:
        for y in g[x]:
            j=(phase[x]+1)%15
            if y not in phase:
                phase[y]=j
                q.append(y)
            assert phase[y]==j
    assert len(phase)==53
    print('vertices edges',len(g),sum(map(len,g.values())))
    words=[]
    for k in range(15):
        bucket=[s for (i,s),j in phase.items() if j==k]
        assert len({s[:24] for s in bucket})==1
        words.append(bucket[0][:24])
        print(f'{k:2}',len(bucket),words[-1])
    for i,v in enumerate('100111200112'):
        assert {s[24] for (j,s),k in phase.items() if k==i}=={v}
    tails={x[1][24]+y[1][24]+z[1][24] for x in g if phase[x]==12 for y in g[x] for z in g[y]}
    assert tails=={'122','210'}
    print('clock 25','100111200112',*sorted(tails))
    for i in range(5):
        column=''.join(w[i] for w in words)
        p=min(r for r in range(1,16) if column==column[r:]+column[:r])
        print('clock',i+1,column,p)
        assert p==(5 if i<4 else 15)
if __name__=='__main__':
    check()
