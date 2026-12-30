"""Check complete multiplication examples, quotienting only by a global renaming.
Rows for each real state contain b symbols. Each column must have m different names.
A repeated transition equates the names of the following digits in its target row.
"""
import json,csv
def test(m,xs,b=10,stop=2,anchor=0):
    w=list(map(int,xs))
    assert all(0<=p<b for p in w)
    par=list(range(b*m))
    def root(i):
        while par[i]!=i:
            par[i]=par[par[i]];i=par[i]
        return i
    r=0;sc=[];ys=[]
    for p in w:
        sc.append(r*b+p)
        r,y=divmod(m*p+r,b)
        ys.append(y)
    first={}
    for x,y in zip(sc,sc[1:]):
        par[root(y)]=root(first.setdefault(x,y))
    if len(first)!=m*b:return dict(covered=len(first),unique=False)
    groups=sorted(set(root(x) for x in range(m*b)))
    neigh={x:set() for x in groups}
    for p in range(b):
        col={root(r*b+p) for r in range(m)}
        for x in col:neigh[x].update(col-{x})
    name={root(r*b+anchor):r for r in range(m)}
    count=0
    def dfs():
        nonlocal count
        if len(name)==len(groups):
            count+=1;return
        opts=None
        for x in groups:
            if x in name:continue
            good=set(range(m))-{name[y] for y in neigh[x] if y in name}
            if not good:return
            if opts is None or len(good)<len(opts):opts=good;v=x
        for n in sorted(opts):
            name[v]=n;dfs();del name[v]
            if count>=stop:break
    dfs()
    return dict(m=m,b=b,n=len(w),covered=len(first),groups=len(groups),names_up_to_limit=count,unique=count==1,output=ys)
if __name__=='__main__':
    with open('later.csv') as f:
        for r in csv.DictReader(f):
            result=test(int(r['second']),r['first'][::-1])
            assert result['unique'] and result.pop('output')==list(map(int,r['answer'][::-1]))
            print(result)
