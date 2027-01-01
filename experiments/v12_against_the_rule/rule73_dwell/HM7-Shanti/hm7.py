"""Finite reduction for a right wall of Rule 73. Standard Python, run with assertions.
Inputs for all m>=4: wall_has, W_big, odd_cells in
https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v12_against_the_rule/wall73.lean
No long orbit or floating point used.
"""
from itertools import product
import csv
from pathlib import Path
P = '10000000101011100'
U = (0,1,1,1,2,3,3)
def words(n):
    return map(''.join,product('01',repeat=n))
def step(s):
    return ''.join(str((73 >> int(s[i:i+3],2)) & 1) for i in range(len(s)-2))
def legal(s):
    # s at a-len(s)..a-1, a even; test each fully known adjacent pair
    return all(s[i:i+2]!=('10' if (len(s)-i)%2 else '01') for i in range(len(s)-1))
def edge(pair):
    x,y=pair
    flip={'1':'0','0':'1'}
    return x+x+flip[x]+flip[y]+y+y+flip[y]
def seed():
    s='0'*256+'1'+'0'*256
    bits=''; shapes=[]; suffix=None
    for t in range(105):
        if t>=3:
            m,r=divmod(t-3,7)
            a=4*m-4
            i=256-t+a
            if r==0:
                if m==4: suffix=s[i-10:i]
                if m>=4: assert s[i:i+17]==P
                bits+=s[i-1]
                shapes.append('')
            shapes[-1]+=s[i+U[r]-1]
        s=step(s)
    for j in range(len(bits)-1): assert shapes[j]==edge(bits[j:j+2])
    return suffix,bits
def successors(s):
    for b in words(3):
        if not legal(b+s): continue
        # first index a-13. After 7 steps it becomes a-6, and last is a+3.
        z=b+s+P[:11]
        e=''
        for r,u in enumerate(U):
            e+=z[13-r+u-1]
            z=step(z)
        assert len(z)==10 and legal(z)
        assert e==edge(s[-1]+z[-1])
        assert (z[-1]=='1')==(s[-1]=='0' and s[-3]==s[-2])
        yield b,z
def check(out=None):
    start,y=seed()
    assert start=='0000001000' and y[4:14]=='0101001010'
    todo=[start]; graph={}; rows=[]
    while todo:
        s=todo.pop()
        if s in graph: continue
        graph[s]=set()
        for pre,z in successors(s):
            graph[s].add(z)
            rows.append((s,pre,z))
            if z not in graph: todo.append(z)
    assert len(graph)==36 and sum(map(len,graph.values()))==61
    paths={(s,s[-1]) for s in graph}
    for n in range(1,12):
        possible={w for s,w in paths}|{y[j:j+n] for j in range(4)}
        if n==2: assert possible=={'00','01','10'}
        if n==3: assert '000' not in possible
        if n==5: assert '10101' not in possible
        if n==7: assert len(possible)==8
        if n==10: assert {w for w in possible if w[7:]==w[:-7]}=={'0101001010'}
        if n==11: assert not any(w[7:]==w[:-7] for w in possible)
        paths={(t,w+t[-1]) for s,w in paths for t in graph[s]}
    # All global constraints below use only these three forbidden factors.
    for n in [11,14]:
        pool=[w for w in words(n) if not any(x in w for x in ('11','000','10101'))]
        assert len(pool)=={11:17,14:29}[n]
        assert min(sum(a!=b for a,b in zip(w,w[7:])) for w in pool)==(1 if n==11 else 2)
    assert sum(a!=b for a,b in zip(y,y[7:14]))==2
    if out:
        with (Path(out)/'graph.csv').open('w',newline='') as f:
            csv.writer(f).writerows([('suffix','extra_left','next_suffix')]+sorted(rows))
    print('Proof checks OK. 36 states, 61 edges. Seed y:',y)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use Python without -O')
    check('.')
