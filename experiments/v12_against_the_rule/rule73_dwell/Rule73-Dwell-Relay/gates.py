import numpy as np
from structure import graph
def channel(u,v):
    assert u!=v
    for k,b in enumerate([100,10,1]):
        a,c=(u//b)%10,(v//b)%10
        if a!=c:return k,min(a,c)-(k==1)
def test_table():
    g=graph()
    P={((s,),s[-1]) for s in g}
    for _ in range(7):P={(s+(v,),w+v[-1]) for s,w in P for v in g[s[-1]]}
    forward={(w[:6],p[0][-4]) for p,w in P}
    inverse={(''.join(z[-4] for z in p[:3]),w[0]) for p,w in P}
    assert len(forward)==7 and len({a for a,b in forward})==7
    assert {a for a,b in forward if b=="1"}=={"001010","010100","100100","101001"}
    assert len(inverse)==8 and {a for a,b in inverse if b=='1'}=={'011','100','101'}
    print('y -> z',sorted(forward))
    print('z -> y',sorted(inverse))
    for key,val in [('1010010',{'0':'0111111','1':'1111111'}),('0010010',{'0':'0100010','1':'0000010'})]:
        got={(w[-1],s[0][-7:]) for s,w in P if w[:-1]==key}
        assert got==set(val.items())
        print('7+1',key,val)
        for path,w in P:
            if w[:-1]!=key:continue
            b=1-int(w[-1])
            cells=[int(path[h][-d]) for h,d in enumerate((0,6,4,4,4,3,2,1)) if h]
            assert cells==[b,b,1-b,1-b,1-b,b,1-b]
    print('all 7 relays OK')
def measure(w):
    y=w&1; M=np.flatnonzero(y[:-2]&y[2:]);R=(np.diff(M)-2)//3
    print('complete markers',len(R))
    got=np.zeros(len(R),dtype='i')
    for u in range(1,7):
        ix=np.flatnonzero(got==0)
        bit=w[M[ix]+3*(u-1)]
        assert np.array_equal(bit,np.where(R[ix]==u,127 if u==1 else 2,63 if u==1 else 34))
        stop=(bit==127 if u==1 else bit==2)
        got[ix[stop]]=u
        print(u,len(ix),int(stop.sum()))
    got[got==0]=7
    assert np.array_equal(got,R)
    for h in range(7):
        js=np.flatnonzero(R>h)
        ix=M[js]+3*h+1
        assert np.array_equal((w[ix]>>5)&1,R[js]>h+1)
    z=(w>>3)&1
    assert np.array_equal(y[:-2],(z[:-2]&(1-z[1:-1]))|((1-z[:-2])&z[1:-1]&z[2:]))
    # Read from depth 4. The test at s+2 is five samples ahead of y at s+7.
    cursor=2;decoded=[];r=1
    for _ in range(int(R.sum())):
        b=(int(w[cursor])>>3)&1
        if b:r+=1;cursor+=3
        else:decoded.append(r);r=1;cursor+=5
    assert np.array_equal(decoded,R)and cursor==M[-1]+2
    print('all marker responses agree, stop and continue',len(R),int(R.sum())-len(R))
if __name__=='__main__':
    import sys
    test_table()
    measure(np.fromfile(sys.argv[1],'B'))
