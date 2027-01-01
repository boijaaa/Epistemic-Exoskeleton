from peel import F,fold,H,product
from functools import lru_cache
# label (p,q) -> b when walking from p to q
D={'01':'110012','02':'110010','10':'121001','12':'120010','20':'101001','21':'101002'}
Q=['100011','111000']
def build(d):
    @lru_cache(None)
    def adv(U,w):
        for b in w:
            U=frozenset((a+x)[1:] for a in U for x in '012' if fold(a+x)==b)
            if not U:return U
        return U
    return frozenset(map(''.join,product('012',repeat=2*d))),adv
def prove():
 S,adv=build(1)
 pairs={b+c for b in H if b[0]=='1'for c in H[b]}
 assert len(pairs)==10
 assert {x for x in pairs if adv(S,x)}==set(D.values())|set(Q)
 E={(x,y)for x in pairs for y in pairs if y[:3] in H[x[3:]] and adv(S,x+y)}
 T={(a,b)for i,a in D.items()for j,b in D.items() if i[1]==j[0]}|{tuple(Q),tuple(Q[::-1])}
 assert E==T and all(a!=b for a,b in E)
 print('pairs',len(pairs),'surviving types',len(D)+len(Q),'adjacencies',len(E))
def analyze(d,n):
 S,adv=build(d)
 active={k:adv(S,b)for k,b in D.items()}
 assert all(active.values())
 for i in range(2,n+1):
    nxt={};bad=[]
    for path,states in active.items():
        for j in '012':
            if j==path[-1]:continue
            p=path+j; new=adv(states,D[p[-2:]])
            if new:nxt[p]=new
            elif p[1:]in active:bad.append(p)
    print(d*2,i,len(nxt),len(bad),bad[:14],flush=True)
    active=nxt
if __name__=='__main__':
 prove()
 for d in [1,2,3,4,5]:analyze(d,9)
