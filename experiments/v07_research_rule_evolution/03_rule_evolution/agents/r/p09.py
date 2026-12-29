def predict(x):
    return int(x[1]!=x[14] or (x[0]!=x[2] and (x[6]!=x[1] or x[13]>=3)))
