def predict(x):
    a,b,c,_,_,_,h,_,j,k,_,_,n,o,p,_,r,_,_,_,_,w,_,_=x
    if a!=c or b!=p:
        return int(b!=p or h!=b or o>=3)
    if j==r and k==w:
        return 0
    d=h-b
    values=(j-5,r-5,j!=r,k!=w,2*k-3,2*w-3,d/2,abs(d)/2,h==b,(n/a-.06)*50,(a-160)/50,abs(j-r),abs(j-r)==1,d*100/a,abs(d)*100/a)
    return int(0.3451+sum(t*v for t,v in zip([0.1586, -0.1679, 0.1284, 0.3112, -0.2147, -0.3173, 0.2008, 0.0958, -0.1491, 0.2699, 0.3718, 0.426, -0.1692, 0.0815, 0.4664],values))>0)
