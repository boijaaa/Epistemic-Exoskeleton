def predict(x):
    if x[1]!=x[14]:
        return 1
    if x[0]!=x[2]:
        return int(x[1]!=x[6] or (x[12]>0 and (x[13]>=3 or (x[8]==4 and x[19]>=6))))
    if x[1]==x[6] and (x[12]<=5 or x[12]*25<x[0]):
        return 0
    return int(x[8]!=x[16] or x[9]!=x[21])
