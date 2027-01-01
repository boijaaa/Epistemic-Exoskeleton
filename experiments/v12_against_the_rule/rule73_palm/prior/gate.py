from periodic_pair import scc

def strip(l,x,limit,track_all=False):
    q=len(x)
    nodes=[(t,-1,x[t]) for t in range(q)]
    edges=[(t,(t+1)%q, l[t]^(1-x[(t+2)%q]) if x[t] else 2) for t in range(q)]
    for depth in range(1,limit+1):
        E=[]
        for u,v,w in edges:
            if w!=1:
                E.extend([(3*u+1,3*v,2),(3*u+2,3*v+1,2)])
            if w!=0:
                f=nodes[u][2]
                E.extend([(3*u,3*v+1,f),(3*u,3*v+2,1-f)])
        comp=scc(E,3*len(nodes))
        E=[(u,v,w) for u,v,w in E if comp[u]==comp[v]]
        if not E:return [],[]
        ids={u:j for j,u in enumerate(sorted({u for u,v,w in E}))}
        new=[]
        for u in ids:
            t,first,_=nodes[u//3]
            y=int(u%3==0)
            if track_all:
                first=2*max(0,first)+y
            elif first<0:
                first=y
            new.append((t,first,y))
        nodes=new
        edges=[(ids[u],ids[v],w) for u,v,w in E]
    return nodes,edges

def word(s):return tuple(map(int,s))
def show(x):return ''.join(map(str,x))
def force(l,x):
    for d in range(1,15):
        vs,es=strip(l,x,d)
        if not es:raise ValueError("impossible")
        y=[set() for _ in x]
        for t,a,_ in vs:y[t].add(a)
        if all(len(z)==1 for z in y):
            return tuple(z.pop() for z in y),d
    raise ValueError("undecided")

def check_copies():
    for name,s in zip('ABC',('10010100','10010010','01010010')):
        rows=[word('00101001'),word(s)]
        ds=[]
        for i in range(4):
            y,d=force(*rows[-2:])
            rows.append(y);ds.append(d)
        print(name,*map(show,rows),ds)
        assert rows[-1]==rows[1]
        assert all(not rows[-1][t] or rows[-2][t]==1-rows[-1][(t+2)%8] for t in range(8))
        assert rows[-1] in [rows[0][i:]+rows[0][:i] for i in range(8)]
if __name__=='__main__':check_copies()

def check_language():
    vs,es=strip(word('01001001'),word('00101001'),25)
    print('Strip 25',len(vs),len(es))
    labels={u:{0} for u,(t,a,_) in enumerate(vs) if t==3}
    phase_edges=[[] for _ in range(8)]
    for u,v,_ in es:phase_edges[vs[u][0]].append((u,v))
    for i in range(32):
        offsets=i%8
        new={}
        for u,v in phase_edges[(3+i)%8]:
            if u not in labels:continue
            extra=int(offsets in (2,5) and not vs[u][1])
            new.setdefault(v,set()).update((3*x if offsets==0 else x)+extra for x in labels[u])
        labels=new
    ws=sorted(''.join('ABC'[(x//k)%3] for k in (27,9,3,1)) for x in set.union(*labels.values()))
    print(*ws)
    assert ws=='AAAA ACCC BACC BBAC BBBA BBBB CBBA CBBB CCBB CCCB CCCC'.split()

def check_6():
    l=word('00101001'*6)
    x=[0]*48
    for i,a in enumerate('ACCCBB'):
        for j in (3,5 if a=='A' else 6,9 if a=='C' else 8):
            x[(8*i+j)%48]=1
    x=tuple(x)
    for i in range(14):
        for d in range(1,16):
            vs,es=strip(l,x,d)
            if not es:
                print('ACCCBB impossible',i,d)
                return
            y=[set() for _ in x]
            for t,a,_ in vs:y[t].add(a)
            if all(len(z)==1 for z in y):
                l,x=x,tuple(z.pop() for z in y)
                break
        else:raise ValueError('undecided')
    raise ValueError('undecided')
if __name__=='__main__':
    if not __debug__:raise ValueError('Do not use python -O')
    check_6()
    check_language()


def check_break():
    # Bits 4..0 of the central entry store f_(i+1)..f_(i+5).
    vs,es=strip(word('01001001'),word('00101001'),5,track_all=True)
    adj=[[] for _ in vs]
    for u,v,_ in es:adj[u].append(v)
    paths=[(u,) for u,(t,_,_) in enumerate(vs) if t==3]
    for _ in range(23):
        paths=[p+(v,) for p in paths for v in adj[p[-1]]]
    out=set()
    for p in paths:
        seq=''.join('CBA'[(vs[p[k+2]][1]>>4)+(vs[p[k+5]][1]>>4)] for k in (0,8,16))
        if seq=='BAC':
            out.add(tuple(''.join(str((vs[u][1]>>j)&1) for u in p[8:16]) for j in (1,0)))
    print('BAC',out)
    assert out=={('01010010','01010010')}

if __name__=='__main__':check_break()
