"""Reverse search over the reachable graph of clocks 0..13."""
from phase import phase,step,digits

def graph(n):
    seed=(1,)+(0,)*n
    V=[seed]
    G={}
    I={seed:[]}
    for w in V:
        G[w]={(1-w[0],)+step(w[1:], w[0]==0, r) for r in (0,1)}
        for x in G[w]:
            if x not in I:
                I[x]=[]
                V.append(x)
            I[x].append(w)
    return seed,G,I

def prove(n=13):
    H=phase()
    seed,G,I=graph(n)
    B={w for w in G if w[1:3]==(0,0)}
    def previous(U):
        return {v for u in U for v in I[u]}
    def back(U):
        for j in range(1,40):
            assert seed not in U
            U=previous(U)
            if U&B:yield j,U&B
            U-=B
            if not U:return
        raise AssertionError('search did not terminate')
    def history(U):
        for j,Q in back(U):
            if j<=3:
                for seq in history(Q):yield (j,)+seq
            else:yield(j,)
    print('n',n,'vertices',len(G),'edges',sum(map(len,G.values())),'J1',len(B))
    clear=[set(G)]
    for j in range(1,29):
        clear.append(previous(clear[-1])-B)
    for e in (0,1):
        U={v for v in previous(clear[28])&B if v[0]==e}
        print('parity',e,'eligible',len(U))
        Z={}
        for v in U:
            paths=set(history({v}))
            for path in paths:
                d=sum(path[:-1])
                if d==3:
                    X={v}
                elif d==5:
                    X=previous(previous({v})-B)&B
                    X={w for w in X if path[1:] in set(history({w}))}
                elif d==0:
                    X={v}
                    for j in (1,2,3):
                        X={u for w in X for u in G[w]} & clear[29-j]
                else:raise AssertionError(path)
                assert X
                assert all(w[:2]==(0,0) for w in X)
                L=11 if d==5 else 10 if d==3 else 9
                Z.setdefault(path,set()).update(w[2:2+L] for w in X)
        assert set(Z)==({(2,3,h) for h in (5,6,8,9)} | {(3,h) for h in (5,6)} if e==0
                       else {(h,) for h in (5,6,8,9,11,14,15)})
        for path,W in sorted(Z.items()):
            d=sum(path[:-1])
            assert {digits(w) for w in W}=={A[d][0]}
            assert {H[w[:7]] for w in W}=={A[d][1]}
            print('chain',tuple(reversed(path)), 'prefix',A[d][0], 'phase',A[d][1])
    for d,(w,h) in A.items():
        W={(0,)+tuple(map(int,w))}
        for j in range(d+1):
            # At T+j, contact 1 yields black at sigma+j+3.
            assert all((v[:2]==(0,0))==(j+3 in ([3,5] if d==5 else [3] if d==3 else [])) for v in W)
            W={step(v,1-j%2,r) for v in W for r in (0,1)}
        expected='121210121' if d else '2101212101'
        assert all(digits(v).startswith(expected) for v in W)
        print('verified',w,d,expected)

A={5:('00220220000',0),3:('0100000100',2),0:('212000212',5)}

if __name__=='__main__':
    prove()
