"""Finite verification from the moving wall lemmas wall_has, W_big and odd_cells."""
from itertools import product, combinations
from pathlib import Path
import csv

def save(name,head,rows):
    with open(name+'.csv','w',newline='') as out:csv.writer(out).writerows([head.split()]+rows)
def step(s):
    return ''.join('1' if s[i:i+3] in ('000','011','110') else '0' for i in range(len(s)-2))
def early():
    s='0'*128+'1'+'0'*128
    w=[]
    for t in range(32):
        if t%7==3:
            i=128-t+4*(t//7)-4
            w.append(s[i-10:i])
        s=step(s)
    return w
def graph():
    a=early()
    todo=[a[4]]
    g={}
    while todo:
        s=todo.pop()
        if s in g:continue
        g[s]=set()
        for b in map(''.join,product('01',repeat=3)):
            p=b+s
            if any(p[i:i+2]==('01' if (len(p)-i)%2==0 else '10')for i in range(len(p)-1)):continue
            p+='10000000101'
            for _ in range(7):p=step(p)
            g[s].add(p);todo.append(p)
    assert len(g)==36 and sum(map(len,g.values()))==61
    assert all(v in g[u] for u,v in zip(a,a[1:]))
    return g
def certificate():
    g=graph()
    routes={(s,s,s[-1]) for s in g}
    for _ in range(9):routes={(s,n,w+n[-1])for s,t,w in routes for n in g[t]}
    out={}
    for s,t,w in routes:out.setdefault(s[-7:],set()).add(w)
    assert len(out)==12
    assert all(len({w[:8]for w in z})==1 for z in out.values())
    save('dictionary','W7 y0_to_y7 y0_to_y9_possible',[[s,min(z)[:8],' '.join(sorted(z))]for s,z in sorted(out.items())])
    branches={(a,b,x[:7],x[7:],z[7:]) for a in out for b in out for x in out[a] for z in out[b]
              if x[:7]==z[:7] and x[7]<z[7]}
    assert branches=={('0111111','1111111','1010010','010','100'),
                      ('0100010','0000010','0010010','010','100')}
    print('Graph OK:',sorted(branches))
    return g
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    certificate()
