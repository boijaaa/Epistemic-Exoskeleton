def predict(x):
    if x[1]!=x[14] or x[0]!=x[6]+x[12]:
        return 1
    if any(x[a]-x[b] not in (0,1) for a,b in ((3,17),(4,18),(5,7),(11,20))):
        return 1
    if x[0]==x[2]:
        return int(x[8]!=x[16] and x[9]!=x[21] and x[1]!=x[6])
    return int(x[1]!=x[6] or (x[12]>0 and (x[13]>=3 or (x[8]==4 and x[19]>=6))))
