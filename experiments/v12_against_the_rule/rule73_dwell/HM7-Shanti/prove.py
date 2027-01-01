"""Exact finite checks using the three HM7 wall lemmas cited in hm7.py."""
from hm7 import P,step,legal,words
import csv
def save(name,heads,rows):
    with open(name+'.csv','w',newline='') as out:csv.writer(out).writerows([heads.split()]+rows)
def seedrows():
    s='0'*600+'1'+'0'*600
    a=[]
    for t in range(330):
        if t%7==3:
            j=600-t+4*(t//7)-4
            a.append(s[j-18:j])
        s=step(s)
    return a
def build(n,early):
    todo=[early[4][-n:]]
    g={}
    while todo:
        s=todo.pop()
        if s in g:continue
        g[s]=set()
        for b in words(3):
            if legal(b+s):
                q=b+s+P[:11]
                for _ in range(7): q=step(q)
                assert len(q)==n
                g[s].add(q); todo.append(q)
    return g
def advance(g,u):
    return {t for s in u for t in g[s]}
def projections(g,u,k):
    return {s[-k:] for s in u}
def prove():
    assert __debug__
    early=seedrows()
    g=build(10,early)
    assert len(g)==36 and sum(map(len,g.values()))==61
    assert all(early[j+1][-10:] in g[early[j][-10:]] for j in range(4))
    # First ambiguous delay. For all smaller delays the graph yields one value.
    Z={s:{s[-1]}for s in g}
    horizon={};table={}; rows=[]
    for h in range(11):
        for d in range(1,11):
            by={}
            for s in g:by.setdefault(s[-d:],set()).update(Z[s])
            if d==7 and h<=7:
                for a,colors in by.items():
                    assert len(colors)==1
                    table[a]=table.get(a,'')+next(iter(colors))
            if d in horizon: continue
            if any(len(v)>1 for v in by.values()):
                pairs=[(i,j) for i in range(len(early)-h) for j in range(i+1,len(early)-h)
                    if early[i][-d:]==early[j][-d:] and early[i+h][-1]!=early[j+h][-1]]
                assert pairs
                i,j=pairs[0]
                horizon[d]=h; rows.append([d,7*(h-1),7*h,i,j,early[i][-d:],early[i+h][-1],early[j+h][-1]])
        Z={s:set.union(*(Z[t]for t in g[s]))for s in g}
    assert list(horizon.values())==[1,2,3,6,6,7,8,9,9,10]
    save('minimal','width through first_ambiguous m1 m2 same_window color1 color2',rows)
    save('dictionary','W7 y0_to_y7',sorted(table.items()))
    assert len(table)==12 and table['0111111']=='10100100' and table['1111111']=='10100101'
    # Earliest possible same visible word, tight examples checked directly below.
    for d,lag in [(7,9),(10,12)]:
        U={s for s in g if s.endswith('0000111111'[-d:])}
        V={s for s in g if s.endswith('1'*d)}
        bounds=[]
        for h in range(lag+1):
            A=projections(g,U,7); B=projections(g,V,7)
            ds={sum(x!=y for x,y in zip(a,b)) for a in A for b in B}
            assert (min(ds)==0)==(h==lag)
            bounds.append([h*7,min(ds),max(ds),' '.join(sorted(A)),' '.join(sorted(B))])
            U=advance(g,U); V=advance(g,V)
        save('bounds'+str(d),'delay lower upper possible_A possible_B',bounds)
    rev={s:{t for t in g if s in g[t]}for s in g}
    u={s for s in g if s.endswith('111111')}
    for expected in ['0001000','0001010','1100011','0000000']:
        u=advance(rev,u)
        assert {s[-7:] for s in u}=={expected}
    H=build(18,early)
    assert len(H)==538
    all18=set(H)|set(early[:4])
    possible10={s[-10:]for s in all18}
    assert len(possible10)==30
    assert {s for s in possible10 if s.endswith('111111')}=={'0000111111','1000111111','1111111111'}
    save('graph18','source target',[(s,t)for s in sorted(H) for t in sorted(H[s])])
    print('Finite checks OK. 12 words, 36 and 538 states; 30 ten-bit projections.')
    return all18,possible10,table
if __name__=='__main__':prove()
