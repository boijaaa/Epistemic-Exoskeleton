"""Three-state identification by one example; no packages required."""
from itertools import product
from pathlib import Path

F = (4,5,0,0,1,1)  # table entry [2*q + x] encodes 3*y + q'
ALT = (5,4,2,2,0,0)  # rename states 1 and 2
start = [(m,0) for m in product(range(6), repeat=6) if m not in (F,ALT)]
assert len(start)==46654

def reduce_candidates(candidates,x,y):
    out=[]
    for m,q in candidates:
        d=m[2*q+x]
        if d//3==y: out.append((m,d%3))
    return out

def trace(w):
    q=0
    out,work='', '0'
    for x in map(int,w):
        y,q=divmod(F[2*q+x],3)
        out+=str(y)
        work+=str(q)
    return out,work

def minimal_examples():
    V,H=[],[]
    def visit(w,q,used,cs):
        if len(used)==6 and len(w)<=7: V.append(w)
        if not cs: H.append(w)
        if len(w)==9:return
        for x in range(2):
            k=2*q+x
            y,r=divmod(F[k],3)
            visit(w+str(x),r,used|{k},reduce_candidates(cs,x,y))
    visit('',0,set(),start)
    assert len(V)==12 and all(len(w)==7 for w in V)
    assert len(H)==9 and all(len(w)==9 for w in H)
    return V,H

def prefix(w):
    cs=start
    q=0
    seen=set()
    v=h=None
    for j,x in enumerate(map(int,w),1):
        k=2*q+x
        seen.add(k)
        y,q=divmod(F[k],3)
        prev=len(cs)
        cs=reduce_candidates(cs,x,y)
        if len(seen)==6 and v is None:v=j
        if not cs and h is None:
            h=j
            break
    return v,h,prev

def step(a):
    return [1-a[0]]+[c-1 if c else 1+((a[i-1]==0)^(a[i+1]==0)) for i,c in enumerate(a[1:-1],1)]
def inputs(A,i):
    return ''.join(str(int((a[i-1]==0)^(a[i+1]==0))) for a in A)
def direct(n):
    # Real cells, from the seed, with a shrinking right boundary, left reflection.
    a=[1]+[0]*(2*n+30)
    rows=[]
    for t in range(n+2):
        rows.append(a[::2])
        a=[int((4*l+2*c+r) in (0,3,6)) for l,c,r in zip([a[1]]+a,a,a[1:])]
    # white now = 0, white next = 1, else 2
    return [[0 if not x else 1 if not y else 2 for x,y in zip(a,b)] for a,b in zip(rows,rows[1:])]
def diagonal(a,t):
    def at(z):return a[z] if z>=0 else t%2
    return tuple(int(4*at(j)+2*at(j-1)+at(j-2) in (0,3,6)) for j in range(9))
def main():
    V,H=minimal_examples()
    print('visible',V)
    print('answer ',H)
    rows=direct(110)
    for a,b in zip(rows,rows[1:]):
        c=step(a)
        assert c==b[:len(c)]
    for t,n in ((18,7),(71,9)):
        A=rows[t:t+n]
        assert A[0][6]==0
        w=inputs(A,6)
        y,c=trace(w)
        assert c==''.join(str(a[6]) for a in rows[t:t+n+1])
        assert w in (V if n==7 else H)
        print('clock 6',t,w,y,c)
    for i,v,h in [(1,7,10),(2,24,26)]:
        w=inputs(rows[:h],i)
        p=prefix(w)
        assert p[:2]==(v,h)
        print('from time 0',i,w,p)
    a=(1,)+(0,)*8
    D=[]
    for t in range(40):
        D.append(a)
        a=diagonal(a,t)
    assert D[30]==D[34]
    for i in range(3,16):
        def bit(j,z): return D[2*i-2+j][z] if z>=0 else j%2
        w=''.join(str(bit(j,j)^bit(j,j-4)) for j in range(7 if i%2 else 9))
        assert w==('1111011' if i%2 else '111011011')
        assert inputs(rows[:2*i-2+len(w)],i)=='0'*(2*i-2)+w
    # check periodic residues t=30,32 separately, including j=8
    for t in [30,32]:
        def at(j,z):return D[30+(t+j-30)%4][z] if z>=0 else j%2
        w=''.join(str(at(j,j)^at(j,j-4)) for j in range(7 if t%4==0 else 9))
        assert w==('1111011' if t%4==0 else '111011011')
    for w in ('00001111011','0000111011011'):
        p=prefix(w)
        print('compressed',w,p)
        assert p[:2]==(len(w)-2,len(w))
    # Every possible start with c_i=0 for i=1,2. Right side padding is
    # immaterial up to t+8. An initial discrepancy at clock 8 cannot
    # change firing at clock 3 in fewer than 10 steps.
    path=Path(__file__).resolve().parents[1]/'local'/'center.txt'
    for i in (1,2):
        A=set()
        for line in path.read_text().splitlines():
            t,z=map(int,line.split())
            a=[z//3**j%3 for j in range(7,-1,-1)]+[0]*12
            if a[i]:continue
            seq=[]
            for _ in range(9):
                seq.append(a)
                a=step(a)
            A.add(inputs(seq,i))
        print('clock',i,'length 9 attainable words',len(A),'successful',sorted(A&set(H)))
        assert not A&set(H)
if __name__=='__main__':main()
