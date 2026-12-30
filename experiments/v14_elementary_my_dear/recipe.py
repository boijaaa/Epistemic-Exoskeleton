"""×3 と ×4 の最短の例題を、何進でも作る(探さずに作る)。作り方は how_to_make.md の1節と2節。

    python recipe.py          40進まで作って確かめ、保存済みの例題と比べる
    python recipe.py 120      120進まで作って確かめる
    python recipe.py --write  results/examples.csv を作り直す
"""
import csv
import sys
from pathlib import Path
from collections import defaultdict
def T(b,j,p,r): return (p*j+r)//b
def loop(b,j,p,r): return T(b,j,p,r)==r
def merge(gs):
    par={}
    def f(x):
        par.setdefault(x,x)
        while par[x]!=x: x=par[x]
        return x
    for a,c in gs: par[f(a)]=f(c)
    d=defaultdict(list)
    for x in list(par): d[f(x)].append(x)
    return [sorted(v) for v in d.values() if len(v)>1]
def lower(b,j):
    even=lambda m: min(2**i+(b-1-i)*(m//2) for i in range(b))-1+m
    S=even(j) if j%2==0 else j*even(j-1)//(j-1)
    return 1+2*j*b-S
def groups(b,j,ds):
    c=0; sc=[]
    for d in ds: sc.append((d,c)); c=T(b,j,d,c)
    first={}; E=[[] for _ in range(j)]
    for i in range(len(ds)-1):
        s=sc[i]; nx=ds[i+1]; r=sc[i+1][1]
        if s in first: E[r].append((first[s],nx))
        else: first[s]=nx
    return set(sc[:-1]),[merge(e) for e in E]
def namings(b,j,rows,limit=2,known=0):
    """名前の付け方(付けかえを除く)を数える。candidates を絞りながら分岐"""
    gid={};mem=[]
    for r in range(j):
        for B in rows[r]:
            for p in B: gid[(p,r)]=len(mem)
            mem.append([(p,r) for p in B])
        for p in range(b):
            if (p,r) not in gid: gid[(p,r)]=len(mem); mem.append([(p,r)])
    full=(1<<j)-1
    nb=[set() for _ in mem]
    for p in range(b):
        g=[gid[(p,r)] for r in range(j)]
        for x in g:
            for y in g:
                if x!=y: nb[x].add(y)
        if len(set(g))<j: return 0
    def assign(dom,todo):
        while todo:
            x=todo.pop()
            for y in nb[x]:
                if dom[y]&dom[x]:
                    dom[y]&=~dom[x]
                    if not dom[y]: return False
                    if dom[y]&(dom[y]-1)==0: todo.append(y)
        return True
    def hidden(dom):
        # 各数字で、名前 v を置ける所が1つだけならそこに決める
        while True:
            ch=False
            for p in range(b):
                g=[gid[(p,r)] for r in range(j)]
                for v in range(j):
                    w=[x for x in g if dom[x]>>v&1]
                    if not w: return False
                    if len(w)==1 and dom[w[0]]!=1<<v:
                        dom[w[0]]=1<<v; ch=True
                        if not assign(dom,[w[0]]): return False
            if not ch: return True
    cnt=0
    def go(dom):
        nonlocal cnt
        if not hidden(dom): return
        o=[(bin(d).count('1'),x) for x,d in enumerate(dom) if d&(d-1)]
        if not o: cnt+=1; return
        x=min(o)[1]
        for v in range(j):
            if dom[x]>>v&1:
                d2=dom[:]; d2[x]=1<<v
                if assign(d2,[x]): go(d2)
                if cnt>=limit: return
    dom=[full]*len(mem); t=[]
    for r in range(j): dom[gid[(known,r)]]=1<<r; t.append(gid[(known,r)])
    if assign(dom,t): go(dom)
    return cnt
def rows3(b):
    # 基準は数字0。残りを2つずつ組にする。組の種類 t: x~y を記憶tで、x~0 と y~0 を残りの2つの記憶で
    cap=[sum(loop(b,3,p,r) for p in range(b))-1 for r in range(3)]
    E=[[],[],[]]; d=list(range(1,b))
    if len(d)%2: z=d.pop(); E[0].append((0,z));E[1].append((0,z))
    for i in range(0,len(d),2):
        t=max(range(3),key=lambda r:cap[r]); assert cap[t]>0; cap[t]-=1
        r,s=[u for u in range(3) if u!=t]
        E[t].append((d[i],d[i+1]));E[r].append((0,d[i]));E[s].append((0,d[i+1]))
    return [merge(e) for e in E],[]
def rows4(b):
    # x1,x2,... を鎖にする。奇数番目のつなぎは記憶2か3、偶数番目は記憶0か1
    cap=[sum(loop(b,4,p,r) for p in range(b)) for r in range(4)]
    E=[[] for _ in range(4)]; n=b-1; E[0].append((0,1));E[1].append((0,1)); pr=defaultdict(list)
    for k in range(1,n):
        U=(2,3) if k%2 else (0,1); a=max(U,key=lambda r:cap[r]); assert cap[a]>0; cap[a]-=1
        c=U[0]+U[1]-a
        E[a].append((k,k+1));E[c].append((0,k+1)); pr[a].append((k,k+1))
    E[2 if n%2 else 0].append((0,n))
    return [merge(e) for e in E],[(0,1),(2,3)]
def realize(b,j,rows,twos):
    """グループごとに「まとめ役の場面」を1つ決め、そこを通るたびに仲間を1つずつ見せる"""
    serve={}; ex=defaultdict(int); gs=[list(map(tuple,R)) for R in rows]
    for r1,r2 in twos:              # 記憶 r1→r2→r1 と回る2つの場面で、大きさ2のグループを1つずつ受けもつ
        for r,o in((r1,r2),(r2,r1)):
            B=next(g for g in gs[r] if len(g)==2 and 0 not in g); gs[r].remove(B)
            s=next((p,o) for p in range(1,b) if T(b,j,p,o)==r); serve[(r,B)]=s; ex[s]=1
    for r in range(j):
        L=[(p,r) for p in range(b) if loop(b,j,p,r)]; assert len(gs[r])<=len(L),(b,j,r,len(gs[r]),len(L))
        for g,s in zip(gs[r],L): serve[(r,g)]=s; ex[s]=len(g)-1
    V=[(p,r) for p in range(b) for r in range(j)]; gid={}; allg=[]
    for r in range(j):
        full=[tuple(g) for g in rows[r]]; u=set().union(*full) if full else set()
        for g in full+[(p,) for p in range(b) if p not in u]:
            allg.append((r,g))
            for p in g: gid[(p,r)]=(r,g)
    normal={r:[] for r in range(j)}
    for v in V:
        if ex[v]==0: normal[T(b,j,*v)].append(v)
    ent={}                          # グループ -> 入ってくる場面(excess+1 本ずつ)
    for r in range(j):
        it=iter(normal[r])
        for g in [g for g in allg if g[0]==r]:
            o=sum(ex[(p,r)] for p in g[1]); A=[serve[g]] if g in serve else []
            while len(A)<o+1: A.append(next(it))
            ent[g]=A
        assert next(it,None) is None
    def comps():
        par={g:g for g in allg}
        def f(x):
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        for g in allg:
            for s in ent[g]: par[f(gid[s])]=f(g)
        return f
    while True:
        f=comps(); done=True
        for r in range(j):
            L=[(g,i) for g in allg if g[0]==r for i,s in enumerate(ent[g]) if ex[s]==0]
            g0,i0=L[0]
            for g,i in L:
                if f(g)!=f(g0): ent[g][i],ent[g0][i0]=ent[g0][i0],ent[g][i]; done=False; break
            if not done: break
        if done: break
    assert len({f(g) for g in allg})==1
    out={v:[] for v in V}
    for (r,g) in allg:              # 木でつなぐ:入る場面は残り回数、出る数字も残り回数
        A=[[s,ex[s]+1] for s in ent[(r,g)]]; B=[[(p,r),ex[(p,r)]+1] for p in g]
        A.sort(key=lambda t:t[1]); B.sort(key=lambda t:-t[1])
        while A and B:
            if len(A)==1 or len(B)==1:
                for a in A:
                    for c in B: out[a[0]].append(c[0])
                break
            a=min(A,key=lambda t:t[1]); c=min(B,key=lambda t:t[1])
            if a[1]==1: c=max(B,key=lambda t:t[1]); out[a[0]].append(c[0]); A.remove(a); c[1]-=1
            else: a=max(A,key=lambda t:t[1]); out[a[0]].append(c[0]); B.remove(c); a[1]-=1
    st=[(0,0)]; tour=[]
    while st:
        v=st[-1]
        if out[v]: st.append(out[v].pop())
        else: tour.append(st.pop())
    return [p for p,_ in reversed(tour)]
def make(b,j):
    R,t=(rows3 if j==3 else rows4)(b); return realize(b,j,R,t)
HERE=Path(__file__).resolve().parent
SIGN='0123456789ABCDEFGHIJ'
def length(b,j): return 9*b//2 if j==3 else 6*b
def table():
    """11進から20進まで。11進から先の数字は A, B, C, …"""
    rows=[]
    for j in(3,4):
        for b in range(11,21):
            ds=make(b,j); c=0; ans=[]
            for d in ds: ans.append((d*j+c)%b); c=T(b,j,d,c)
            text=lambda v:''.join(SIGN[d] for d in reversed(v))
            assert (int(text(ds),b)*j)%b**len(ds)==int(text(ans),b)     # 本当のかけ算になっている
            rows.append([b,j,len(ds),text(ds),text(ans)])
    return rows
def main():
    path=HERE/'results'/'examples.csv'; rows=[['base','times','digits','number','answer']]+[[str(x) for x in r] for r in table()]
    if '--write' in sys.argv:
        with open(path,'w',newline='') as f: csv.writer(f,lineterminator='\n').writerows(rows)
        print('書いた:',path.name); return
    hi=int(sys.argv[1]) if len(sys.argv)>1 else 40
    for j,lo in((3,4),(4,7)):
        for b in range(lo,hi+1):
            ds=make(b,j); sc,g=groups(b,j,ds)
            assert len(ds)==length(b,j)==lower(b,j),('桁数',b,j)
            assert len(sc)==j*b,('出てこない場面がある',b,j)
            assert namings(b,j,g)==1,('筆算が1つに決まらない',b,j)
        print(f'×{j}: {lo}進から{hi}進まで、どれも最短の桁数で、合う筆算は1つだけ')
    with open(path,newline='') as f: assert list(csv.reader(f))==rows,'保存済みの例題と違う'
    print('保存済みの例題と一致')
if __name__=='__main__': main()
