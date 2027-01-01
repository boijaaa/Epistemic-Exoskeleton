from local import *
import sys,csv
I,J=417426,5501478
H,N=134,512
def dump(file,header,rows):
    with open(file,'w') as f:csv.writer(f).writerows([header.split()]+rows)
def get(k):
    with open('wall512.bin','rb') as f:
        f.seek(64*k)
        b=f.read(64); assert len(b)==64
        return int.from_bytes(b,'little')
def direct(x,h):
    z=format(x,'0512b')
    a=[int(z[-1])]
    for k in range(h):
        z+='10000000101'
        for _ in range(7):
            z=''.join('1' if z[i:i+3] in ('000','011','110') else '0' for i in range(len(z)-2))
        a.append(int(z[-1]))
    return a
def firstgap(A,B):
    return next((k for k,(x,y) in enumerate(zip(A,B))if (x^y)&1),-1)
if 'generate' in sys.argv:
    with open('windows.txt','w') as f:
        for k in (I,J):print(k,hex(get(k)),file=f)
a,b=[int(s.split()[1],16) for s in open('windows.txt')]
A,B=(trace(x,N,H) for x in (a,b))
for k,X in [(I,A),(J,B)]:
    assert direct(X[0],H)==[x&1 for x in X]
    for h,x in enumerate(X):
        assert ok(x,N-3*h)
        if 'generate' in sys.argv:assert x==get(k+h)%(1<<(N-3*h))
assert firstgap(A,B)==H and A[-1]&1==0 and B[-1]&1==1
print('first difference y',firstgap(A,B),'z',firstgap([x>>3 for x in A],[x>>3 for x in B]))
print('first difference at seam',distance(a^b),[j for j in range(1,131) if ((a^b)>>(j-1))&1])
ca,cb=back(A,H),back(B,H)
print('7-step certificates',ca[0],cb[0])
P=front(A,B,N,H)
print('one backward chain',P[0],P[-1])
dump('path.csv','step input_depth output_depth parent_I parent_J',P)
R=[]
for h,(x,y) in enumerate(zip(A,B)):
    R.append([h,I+h,J+h,distance(x^y),x&1,y&1,x>>3&1,y>>3&1,ca[h],cb[h]])
dump('trace.csv','h I J first_different_depth y_I y_J z_I z_J need_I need_J',R)
print(*R[::10],*R[-5:],sep='\n')
for i,x in enumerate([a,b]):
    one=[]
    for j in range(1,404):
        xx=x^(1<<(j-1))
        if ok(xx,N) and out(xx,H)!=i:one.append(j)
    print('counterfactual',i,one)
for u,v in [(a,b),(b,a)]:
    rows=[]
    for d in range(64,141):
        w=v^((v^u)&((1<<d)-1))
        if not ok(w,N):continue
        Y=trace(w,N,H)
        rows.append([d,Y[-1]&1,firstgap(A,Y),firstgap(B,Y)])
    print('switches',[(x,y)for x,y in zip(rows,rows[1:]) if x[1]!=y[1]])
    dump('hybrid'+str(u==b)+'.csv','depth final_y first_vs_I first_vs_J',rows)
