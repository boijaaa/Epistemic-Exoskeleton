"""Two finite lemmas for the interval theorem. No sampling or boundary model."""
from itertools import product

def switch():
    # Time relative to the first even firing E. Clocks 1 through 4.
    states=set(product(range(3), repeat=4))
    sizes=[]
    for t in range(-9,7):
        must_fire=t in (-9,-7,-5,-3,0,2,4,6)
        new=set()
        for c in states:
            if (c[0]==0)!=must_fire:
                continue
            for right in (0,1):
                ring=(t%2,)+tuple(int(y==0) for y in c)+(right,)
                new.add(tuple(y-1 if y else 1+(ring[j]^ring[j+2])
                              for j,y in enumerate(c)))
        states=new
        sizes.append(len(states))
    print("switch, -9 through +6",sizes)
    assert not states and sizes[-2]>0

W=[''.join(bits) for bits in product('01',repeat=7)
   if '11' not in ''.join(bits) and '000' not in ''.join(bits)]
def meet(left,mid):
    return ''.join('1' if a==b=='1' else '0' for a,b in zip(left,mid))
def ok(mask,x,y):
    # mask = left & x. Only the firing times of x matter.
    return all(x[t]=='0' or ((x[t+2]=='1')==(mask[t]==y[t])) for t in range(5))
def wait(x):
    return x[4:].index('1')

def scan(p):
    # v=E-p. Read the seven times v-4 to v+2.
    f0=''.join(str((j-4-p)%2) for j in range(7))
    init={(x,meet(f0,x)) for x in W if x[0]==x[p+1]==x[p+4]=='1'}
    assert len(init)==1 and len(W)==12
    todo=set(init)
    seen=set()
    print("p =",p,"start",sorted(init))
    while todo:
        x,mask=min(todo)
        todo.remove((x,mask))
        if (x,mask) in seen:continue
        seen.add((x,mask))
        nxt=set()
        stop=set()
        for y in W:
            m=meet(x,y)
            if not ok(mask,x,y) or not any(ok(m,y,z) for z in W):continue
            if (wait(x)-wait(y))%2:
                nxt.add((y,m))
            else:
                d=max(wait(x),wait(y))
                assert x[4+d]==y[4+d]=='1'
                assert not any(ok(m,y,z) and y[1+d]==z[1+d]=="1" for z in W)
                stop.add((y,d))
        todo.update(nxt-seen)
        print(x,mask,"continue",sorted(nxt),"end",sorted(stop))
    print("reachable",len(seen))
    assert len(seen)==7
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    switch()
    for p in (1,2):scan(p)
