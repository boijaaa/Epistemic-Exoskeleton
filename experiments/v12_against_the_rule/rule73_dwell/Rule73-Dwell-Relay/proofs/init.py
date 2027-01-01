# Check the four exceptional early times against all lags in the test.
def initial():
    tmax=7*(3+69)+3
    d=50
    x=[1]+[0]*(tmax+4*72+d)
    windows=[]
    for t in range(tmax+1):
        if t%7==3:
            m=t//7
            w=''.join(str(x[abs(i)]) for i in range(4*m-4-d,4*m-4))
            windows.append(w)
        x=[(73>>(4*x[abs(i-1)]+2*x[i]+x[i+1]))&1 for i in range(len(x)-1)]
    assert len(windows)==73
    assert all(windows[m]!=windows[m+k] for m in range(4) for k in range(1,70))
    print('m=0..3, lag=1..69: no return at width 50')
initial()
