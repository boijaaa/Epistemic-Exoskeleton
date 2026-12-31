"""Real single-seed certificates. No wall data or periodic approximation."""
from phase import phase,digits
from collections import defaultdict

def sample(n):
    width = n//2 + 64
    mask = (1<<width)-1
    a,b = mask-1,1
    for j in range(n+1):
        x,y = a&0xffffffff,b&0xffffffff
        yield tuple(0 if x>>i&1 else 1 if y>>i&1 else 2 for i in range(32))
        mirror = a<<1 | ((a>>1)&1)
        a,b = b,~(b | (a & (mirror ^ (a>>1)))) & mask

def impossible(E,width,mod):
    N = defaultdict(set)
    for w,v in E:
        x,y=w[:width],v[:width]
        N[x].add((y,1))
        N[y].add((x,-1))
    H={}
    for z in sorted(N):
        if z in H:continue
        q=[z]
        H[z]=0
        for x in q:
            for y,d in sorted(N[x]):
                h=(H[x]+d)%mod
                if y not in H:q.append(y);H[y]=h
                if H[y]!=h:return True
    return False

def main(n=144420):
    H=phase()
    C=list(sample(n))
    B=[t+1 for t,c in enumerate(C) if c[1:3]==(0,0)]
    E=set()
    P=[]
    for a,b in zip(B,B[1:]):
        if b+2>=10000:break
        for i in range((b-a-1)//3,0,-1):
            r=b+2-3*i
            assert C[r][i:i+2]==C[r+3][i-1:i+1]==(0,0)
            w=C[r][i+2:i+9]
            v=C[r+3][i+1:i+8]
            assert H[v]==(H[w]+1)%8
            E.add((w,v))
    print('actual transitions, distinct',len(E))
    for m,width in ((2,1),(4,2),(8,7)):
        assert impossible(E,width-1,m)
        assert not impossible(E,width,m)
        print('minimum initial width, mod',m,width)
    S=[(u,v) for u,v in zip(B,B[1:]) if v-u>3]
    for s in ('00220220000','0100000100','212000212'):
        Q={}
        for (a,b),(u,v) in zip(S,S[1:]):
            X=digits(C[b+2][2:14])
            if X.startswith(s[:-1]):
                assert X.startswith(s)==(v-u>=29)
                if (v-u>=29) not in Q:
                    Q[v-u>=29]=(b+2,b-a,X,u-b,v-u)
        assert len(Q)==2
        print('prefix',s,'false',Q[False],'true',Q[True])

if __name__=='__main__':
    main()
