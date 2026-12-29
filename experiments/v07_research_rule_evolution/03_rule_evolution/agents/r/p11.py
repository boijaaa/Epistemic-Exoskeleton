def predict(x):
    a,b,c,_,_,_,h,_,j,k,_,_,n,o,p,_,r,_,_,_,_,w,_,_=x
    if a!=c or b!=p:
        return int(b!=p or h!=b or o>=3)
    if j==r and k==w:
        return 0
    d=h-b
    values=(j-5,r-5,j!=r,k!=w,2*k-3,2*w-3,d/2,abs(d)/2,h==b,(n/a-.06)*50,(a-160)/50,abs(j-r),abs(j-r)==1,d*100/a,abs(d)*100/a)
    return int(0.4805+sum(t*v for t,v in zip([0.1061, -0.1163, 0.0884, 0.2298, -0.1591, -0.3088, 0.2143, 0.048, -0.0876, 0.264, 0.4424, 0.3105, -0.1337, 0.0231, 0.5111],values))>0)
