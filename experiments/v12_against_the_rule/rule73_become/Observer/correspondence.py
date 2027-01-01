"""Rule 73 on rows with O_i <= E_i E_{i+1}, clocks and history. Python 3.10+."""
from itertools import product

def rule(a,b,c):
    return int((a,b,c) in ((0,0,0),(0,1,1),(1,1,0)))

def tick(a,b,c):
    return b-1 if b else 1+((a==0)^(c==0))

def read(a,b,c):
    return b*(1+(a^c))

def project(left,right):
    return (int(left!=1),int(left==right==0))

def local():
    # E_{i-1},O_{i-1},E_i,O_i,E_{i+1}. Extendible by zeros on both ends.
    total=0
    for a,b,c,d,e in product((0,1),repeat=5):
        if b>a*c or d>c*e:continue
        total+=1
        C=read(b,c,d)
        assert rule(b,c,d)==int(C!=1)
        assert rule(c,d,e)==int(c==e==0)
        assert rule(a,b,c)==int(a==c==0)
        assert c==int(C!=0)
        assert b^d==int(C==2)
    print("Legal cell windows",total)
    for a,b,c in product(range(3),repeat=3):
        L=project(a,b);M=project(b,c)
        assert L[1]<=L[0]*M[0]
        assert read(L[1],M[0],M[1])==tick(a,b,c)
    print("Clock windows",27)

def cyclic_update(w):
    return ''.join(str(tick(int(w[i-1]),int(w[i]),int(w[(i+1)%len(w)]))) for i in range(len(w)))

def realized(w):
    # Reconstruct odd cells by XOR, and try both hidden initial values.
    for bit in (0,1):
        s=bit
        for c in w:
            if c=='0' and s:break
            s^=int(c=='2')
        else:
            if s==bit:return True
    return False

def obstruction():
    for target,rows in [('000000',['111111']), ('111111',['000000','222222','022022']),
                        ('010101',['101010','121212','101212']),
                        ('101010',['010101','212121','012121'])]:
        assert len(set(rows))==len(rows)
        for s in rows:
            assert realized(2*s)  # cell period can double
            assert cyclic_update(s)==target
        assert cyclic_update(cyclic_update(target))==target
        print("2-cycle",target,"verified predecessors",rows)
    assert all((tick(a,b,c)==0)==(b==1) for a,b,c in product(range(3),repeat=3))
    for x in product((0,1),repeat=4):
        # 0 -> 1 -> 0 and 1 -> 0 -> 1 need equal neighbors on the cycle.
        y=''.join(map(str,x))
        assert (cyclic_update(cyclic_update(y))==y)==(x[:2]==x[2:])

def triples():
    # Pair q,q' of clocks two ticks earlier. Prove a three-bond step at a time.
    found=[]
    for a,b in product(product(range(3),repeat=3), repeat=2):
        X=(1,)+a;Y=(1,)+b
        if 2 in X+Y:continue
        if any(s[i]==0 and ((s[i-1]==0)==(s[i+1]==0)) for s in (X,Y) for i in (1,2)):continue
        if any((X[i]==X[i+1]==1)==(Y[i]==Y[i+1]==1) for i in range(3)):continue
        found.append((X,Y))
    assert found==[((1,0,0,1),(1,1,1,1)),((1,1,1,1),(1,0,0,1))]
    print("Complementary triples",found)

if __name__=='__main__':
    local();obstruction();triples()
