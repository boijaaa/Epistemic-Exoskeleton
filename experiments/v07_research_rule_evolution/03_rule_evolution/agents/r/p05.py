def predict(x):
    return int((x[8]!=x[16] or x[9]!=x[21]) and not(x[1]==x[6] and x[21]==2 and x[12]*20<x[0]))
