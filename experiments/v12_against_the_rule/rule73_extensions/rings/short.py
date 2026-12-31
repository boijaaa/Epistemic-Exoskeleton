"""Exact preimage counts using six-clock blocks."""
from word import A,B,advance,shrink,graph,count
from itertools import product

def words(n):
    return map(''.join, product('012',repeat=n))

def fixed(edges):
    while True:
        sources={a for a,b in edges}
        targets={b for a,b in edges}
        new=[(a,b) for a,b in edges if a in targets and b in sources]
        if len(new)==len(edges):
            return sorted(sources),new
        edges=new

def matrix(states,edges):
    return [[edges.count((a,b)) for b in states] for a in states]

def characteristic(m):
    """Newton identities. Coefficients from highest to lowest degree."""
    p=[1]
    traces=[]
    power=m
    for k in range(1,len(m)+1):
        traces.append(sum(row[i] for i,row in enumerate(power)))
        t=-sum(c*r for c,r in zip(p,traces[::-1]))
        assert t%k==0
        p.append(t//k)
        power=[[sum(a*b for a,b in zip(row,col)) for col in zip(*m)] for row in power]
    return p

def one():
    for word,expected in ((A,['110111','112111']),(B,['000001'])):
        matches={x[1:7] for x in words(8) if shrink(x)==word}
        assert matches==set(expected)
        for a,b,c in product(matches,repeat=3):
            assert shrink(a[-1]+b+c[:1])==word
        print(word,sorted(matches))

def two():
    states,edges=fixed([(x[:2],x[-2:]) for x in words(8) if shrink(x) in ('110111','112111')])
    m=matrix(states,edges)
    print(states,m,characteristic(m))
    assert states==['00','02','20','22']
    assert characteristic(m)==[1,-13,-5,1,0]
def graph3():
    e=[]
    for a in map("".join,product("012",repeat=7)):
        if shrink(shrink(shrink(a)))!=A[0]:continue
        for suffix in map("".join,product("012",repeat=5)):
            x=a+suffix
            if shrink(shrink(shrink(x)))==A:
                e.append((x[:6],x[6:]))
    states,edges=fixed(e)
    m=matrix(states,edges)
    print('edge counts',len(e),len(edges))
    print(states,m,characteristic(m))
    assert states=="001001 001002 010010 010012 100100 111111".split()
    assert m==[[int(y in s) for y in 'abcdef'] for s in ('f','abe','e','abe','cd','ab')]
    assert characteristic(m)==[1,-1,-3,1,2,0,0]
    viable=[]
    for a,b in edges:
        x=a+b
        if any(shrink(''.join(t))==x[1:-1] for t in product(*({'0':'1','1':'02','2':'0'}[q] for q in x))):
            viable.append((a,b))
    core,edges=fixed(viable)
    print('extendible core',edges)
    assert len(core)==4 and len(edges)==4
    assert all((y,x) in edges and x!=y for x,y in edges)

def check_small_rings():
    for k in (1,2):
        inds={'0':'1','1':'02','2':'0'}
        level=[A*k]
        counts=[]
        while level:
            counts.append(len(level))
            level=[x for y in level for t in product(*(inds[z] for z in y))
                   if advance(x:=''.join(t))==y]
        print('all depths, length',6*k,counts)
        assert len(counts)-1==(3 if k==1 else 24)
        assert counts[1:4]==[2**k, [13,179][k-1], 2**k+1+2*(-1)**k]
        if k==2: assert counts[4]==2*(68+16)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not use -O')
    one()
    two()
    graph3()
    count()
    graph()
    check_small_rings()
