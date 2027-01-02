"""Independent tiny check: enumerate words at the first successful length.
For b=m=3 there are 3^13 input words. No transfer states are used.
"""
from itertools import product, permutations
from compact import evaluate

def direct(b,m,n):
    assert 2<=m<=b
    W=m*b
    target=[(m*p+r)//b for r in range(m) for p in range(b)]
    full=(1<<W)-1
    # Fix the permutation at digit 0. For each alternative assignment
    # and row, list all masks of digits on which it is constant.
    e=tuple(range(m))
    alternatives=[]
    for rest in product(permutations(e),repeat=b-1):
        if all(z==e for z in rest):continue
        rename=(e,)+rest
        alternatives.append([[len({rename[i][r] for i in range(b) if mask>>i&1})<=1
                            for mask in range(1<<b)] for r in range(m)])
    def visit(t,left,used,follow):
        if W-used.bit_count()>left:return 0
        if left==0:
            if used!=full:return 0
            nontrivial=[(target[i],v) for i,v in enumerate(follow) if v&(v-1)]
            for a in alternatives:
                if all(a[r][v] for r,v in nontrivial):return 0
            return 1
        ans=0
        old=follow[t]
        for d in range(b):
            follow[t]=old | (1<<d)
            ans+=visit(target[t]*b+d,left-1,used | (1<<t),follow)
        follow[t]=old
        return ans
    if n<1:return 0
    return sum(visit(p,n-1,0,[0]*W) for p in range(b))

if __name__=='__main__':
    for b,m,limit in [(2,2,6),(3,2,9),(3,3,13)]:
        result=[direct(b,m,n) for n in range(limit+1)]
        L,top,hits=evaluate(b,m,limit)
        assert not any(result[:-1]) and result[-1]>0 and hits=={limit:result[-1]} and L==limit
        print('b, m =',b,m,'total sufficient input counts for lengths 0 through',limit,':',result)
