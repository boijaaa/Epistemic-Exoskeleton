def predict(x):
    a,b,c,_,_,_,h,_,j,k,_,_,n,o,p,_,r,_,_,_,_,w,_,_=x
    if a!=c or b!=p:
        return int(b!=p or h!=b or o>=3)
    if j==r and k==w:
        return 0
    d=h-b
    values=(j-5,r-5,j!=r,k!=w,2*k-3,2*w-3,d/2,abs(d)/2,h==b,(n/a-.06)*50,(a-160)/50,abs(j-r),abs(j-r)==1,d*100/a,abs(d)*100/a)
    return int(0.4767+sum(t*v for t,v in zip([0.2103, 0.0158, 0.1079, 0.1688, -0.1452, -0.3196, 0.2326, 0.006, -0.1238, 0.3098, 0.3303, 0.2887, -0.0728, 0.0505, 0.4861],values))>0)
