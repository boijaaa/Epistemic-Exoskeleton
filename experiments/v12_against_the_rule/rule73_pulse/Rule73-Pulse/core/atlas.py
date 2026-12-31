"""Rule 73 sampled at positions 3j. Bare Python 3.10+. One state for every 6 cells."""
from itertools import product,combinations
from pathlib import Path
import csv
if not __debug__: raise RuntimeError("do not disable assertions")

def evolve(w):
    return tuple(int(4*a+2*b+c in (0,3,6)) for a,b,c in zip(w,w[1:],w[2:]))

def legal(w,x):
    return all(not w[i] or (w[i-1] and w[i+1]) for i in range(1,len(w)-1) if (x+i)%2)

def windows(length,left):
    for w in product((0,1),repeat=length):
        if not legal(w,left):continue
        rows=[w]
        for _ in range(4):rows.append(evolve(rows[-1]))
        yield rows

def insert(T,key,value):
    assert T.setdefault(key,value)==value

def project():
    D={}
    for rows in windows(12,-4):
        obs=tuple(a[x-j] for j,a in enumerate(rows) for x in (4,7))
        insert(D,obs,rows[-1][1:3])
    N=[{},{}]
    for p in range(2):
        for rows in windows(15,p-7):
            obs=tuple(a[x-j] for j,a in enumerate(rows) for x in (4,7,10))
            insert(N[p],obs,evolve(rows[-1])[2])
    return D,N

def bit(key,p):
    return key[1] if p else key[0]^key[2]

def compact(D,N):
    decode={}
    carry=[{},{}]
    for k,y in D.items():
        insert(decode,tuple(k[i] for i in (1,2,3,5,6,7)),y)
    for p in (0,1):
        for k,y in N[p].items():insert(carry[p],k[3:]+(bit(k,p),),y)
    return decode,carry

def text(w):return ''.join(map(str,w))

def masks(T):
    # Distinguish all observed pairs with different answers.
    n=len(next(iter(T)))
    K=[(int(text(x),2),y) for x,y in T.items()]
    dif={a^b for a,y in K for b,z in K if y!=z}
    for count in range(n+1):
        M=[]
        for I in combinations(range(n),count):
            m=sum(1<<(n-1-i) for i in I)
            if all(m&d for d in dif):M.append(I)
        if M:return M
    raise ValueError

def raw(n):
    # Finite XOR with the alternating background, reflected about the origin.
    # Independent bit-parallel full-cell evolution. A pad of zeroes lies outside.
    length=n+65
    mask=(1<<length)-1
    a=1
    X=[]
    for t in range(n+1):
        X.append(a)
        l=(a<<1)|((a>>1)&1)
        r=(a>>1)|((t%2)<<(length-1))
        a=(~(l|a|r)|(a&(l^r)))&mask
    return X

def at(X,t,x):return (X[t]>>abs(x))&1

def sample(X,t,x):
    return tuple(at(X,u,x+j) for u in range(t-4,t+1) for j in (-3,0,3))

def real(D,N):
    X=raw(500)
    R={};S=[{},{}]
    for t in range(4,500):
        for x in range(0,501,3):
            v=sample(X,t,x)
            p=x%2
            y=at(X,t+1,x)
            assert N[p][v]==y
            insert(S[p],v,y)
            if p:continue
            u=tuple(at(X,j,x+b) for j in range(t-4,t+1) for b in (0,3))
            h=(at(X,t,x+1),at(X,t,x+2))
            assert D[u]==h
            insert(R,u,h)
    for x,a,b in ((6,26,46),(3,8,38)):
        m=sample(X,a,x)
        n=sample(X,b,x)
        assert m[3:]==n[3:] and at(X,a+1,x)!=at(X,b+1,x)
        for t,v in [(a,m),(b,n)]:
            print('witness x',x,'end',t,'prior',text(v[:3]),'4x3',text(v[3:]),'carry',bit(v,x%2),'answer',at(X,t+1,x))
    for t in (11,35):
        u=tuple(at(X,j,6+b) for j in range(t-4,t+1) for b in (0,3))
        assert text(u[2:])=="10100010"
        print('decode x=6,9 end',t,'observations',text(u),'hidden',text(D[u]))
    for name,allT,actualT in [('hidden',D,R),('even',N[0],S[0]),('odd',N[1],S[1])]:
        M=masks(allT);A=masks(actualT)
        assert len(M[0])==len(A[0])
        print(name,'bound',len(allT),'observed',len(actualT),'minimum',len(M[0]),'mask',M[0])

def tick(z,j,T):
    # A state at sampled column j holds a sliding window, 4 even or 5 odd.
    k=tuple(z[b][u] for u in range(-4,0) for b in (j-1,j,j+1))
    c=z[j][0] if j%2 else z[j-1][0]^z[j+1][0]
    return z[j][1:]+(T[j%2][k+(c,)],)

def check_orbit(D,T,n=1100):
    # Explicit seed of the projected system. Only cells x=0, ±3 are in the cone.
    z={}
    radius=n//3+5
    for j in range(-radius,radius+1):
        w={0:'10101',1:'01000'}.get(abs(j),'01010')
        z[j]=tuple(map(int,w[0 if j%2 else 1:]))
    X=raw(n)
    tested=0
    for t in range(4,n+1):
        for j in range(-t//3-1,t//3+2):
            assert z[j][-1]==at(X,t,3*j)
            tested+=1
            e,o=(j,j+1) if j%2==0 else (j+1,j)
            u=z[o][-5:-1]
            key=(u[0],z[e][-4],u[1],u[2],z[e][-2],u[3])
            h=D[key]
            if j%2:h=h[::-1]
            assert h==(at(X,t,3*j+1),at(X,t,3*j+2))
            tested+=2
        if t==n:break
        r=t//3+3
        # Points beyond r are in the uniform background. All read sites are simultaneous.
        new={j:tick(z,j,T) for j in range(-r,r+1)}
        for j in (-r-1,r+1,-r-2,r+2):
            if j in z:new[j]=tuple(v%2 for v in range(t-2-j%2,t+2))
        z.update(new)
    print('projected orbit from seed through',n,'matched full-cell bits',tested)

def save(D,T,directory):
    for name,tab in [('hidden',D),('even',T[0]),('odd',T[1])]:
        with open(Path(directory)/(name+'.csv'),'w',newline='') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow(['observations','result'])
            for k,v in sorted(tab.items()):writer.writerow([text(k),v if type(v)==int else text(v)])
if __name__=='__main__':
    import sys
    D,N=project()
    H,C=compact(D,N)
    print('compact rows',len(H),len(C[0]),len(C[1]))
    real(D,N)
    check_orbit(H,C)
    if len(sys.argv)>1:save(H,C,sys.argv[1])
