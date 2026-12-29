def predict(x):
    if x[1]!=x[14]:
        return 1
    return int(x[0]!=x[2] and (x[1]!=x[6] or x[13]>=3 or (x[8]==4 and x[19]>=6)))
