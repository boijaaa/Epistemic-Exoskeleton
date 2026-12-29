def predict(x):
    return int(x[1]!=x[14] or (x[0]!=x[2] and (x[1]!=x[6] or x[13]>2 or x[12]>5)))
