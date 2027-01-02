"""Necessary condition on an even number of rows represented by bit masks."""
def boundary_rank(rows,W):
    """Return internal count, rank, projected rank, odd components, passes.
    An error indicates missing or overlapping digits in an input row.
    """
    h=len(rows)
    U=sum(rows[0])
    if h<2 or h%2 or not 0<W<U or W&~U:raise ValueError("even h and nonempty proper W required")
    internal=0
    crossing=[]
    for i,row in enumerate(rows):
        seen=0
        for a in row:
            if a<=0 or a&seen:raise ValueError("bad block")
            seen|=a
            if not a&W:continue
            if a&~W:crossing.append((a&W,i))
            else:internal+=1
        if seen!=U:raise ValueError("row does not cover positions")
    labels=list(range(len(crossing)))
    reduced=list(range(h))
    def join(v,i,j):
        a,b=v[i],v[j]
        if a!=b:
            for k,t in enumerate(v):
                if t==a:v[k]=b
    for i,(x,r) in enumerate(crossing):
        for j in range(i):
            y,s=crossing[j]
            if x&y:
                join(labels,i,j)
                join(reduced,r,s)
    rank=len(labels)-len(set(labels))
    projected=h-len(set(reduced))
    odd=sum(reduced.count(i)%2 for i in set(reduced))
    upper=(h*W.bit_count()-h+2)//2
    ok=(internal<upper or (internal==upper and rank==projected and rank<=h-2 and odd>=2))
    return internal,rank,projected,odd,ok
