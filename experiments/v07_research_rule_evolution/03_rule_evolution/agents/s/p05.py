def predict(x):
    if x[1]==x[6] and x[12]<=4:
        return 0
    return int(x[8]!=x[16] or x[9]!=x[21])
