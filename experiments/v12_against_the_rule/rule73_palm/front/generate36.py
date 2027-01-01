"""Reconstruct the interface using only the B block and the (36,5) shift.

Python 3, no input files. Standard output is the exact front36.txt certificate.
"""
B=("10010010","10010100","01010101","10010100","10010010")
WIDTH=72
MASK=(1<<WIDTH)-1


def target(n):
    i=(-n)%5
    return int(B[i][((n+36*i)//5)%8])


def extend(w,x):
    # The bit at offset i represents F(n+i), including the candidate F(n).
    z=2*w+x
    if x and ((z>>5)&1):return None
    if not (x or ((z>>5)&1) or ((z>>10)&1)):return None
    a,b,c=((z>>j)&1 for j in (36,41,46))
    if c!=(not (b or (a and (x^(z>>72))))):return None
    return z&MASK


def find_cycle():
    exhausted=set()
    for n in range(40):
        w=sum(target(n+j+1)<<j for j in range(WIDTH))
        v=extend(w,1-target(n))
        if v is None or v in exhausted:continue
        stack=[(v,0)]
        position={v:0}
        while stack:
            u,x=stack.pop()
            if x==2:
                exhausted.add(u)
                del position[u]
                continue
            stack.append((u,x+1))
            r=extend(u,x)
            if r is None or r in exhausted:continue
            if r in position:
                split=position[r]
                # We walked in descending n. Return words in increasing n.
                digits="".join(str(a&1) for a,_ in stack)
                return n,digits[split:][::-1],digits[:split][::-1]
            position[r]=len(stack)
            stack.append((r,0))
    raise ValueError("no interface")


if __name__=="__main__":
    n,outer,transition=find_cycle()
    print("B",36,n,len(outer),len(transition))
    print(outer)
    print(transition)
