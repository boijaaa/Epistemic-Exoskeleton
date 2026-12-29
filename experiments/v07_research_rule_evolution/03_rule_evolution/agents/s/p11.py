def predict(x):
    if x[1]!=x[14]:
        return 1
    if x[0]!=x[2]:
        return int(x[1]!=x[6] or (x[12]>0 and (x[13]>=3 or (x[8]==4 and x[19]>=6))))
    h=x[8]-x[16]
    i=x[9]-x[21]
    if not h and not i:
        return 0
    d=x[1]-x[6]
    n=max(x[12],x[0]-x[1])
    q=min(n/x[0],.08)
    a=min(n,11)
    score=.591+.394*min(abs(d),3)+.042*a-.265*x[21]-.182*x[9]+.363*(h*i!=0)+.247*abs(h)+3.37*q
    score+=.531*((h*d>0)-(h*d<0))+.302*((i*d>0)-(i*d<0))
    if d==0:
        score+=-.784+10.754*q+.178*a-.765*x[21]
    return int(score>=0)
