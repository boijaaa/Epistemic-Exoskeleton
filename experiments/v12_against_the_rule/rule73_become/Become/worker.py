def bit(r,a,b,c):return r>>(4*a+2*b+c)&1
def step(state,r):
    bg=state[0]
    out=[bit(r,bg,bg,bg)]
    for side,w in enumerate(state[1:]):
        a=(bg,bg)+w
        out.append(tuple(bit(r,*a[j:j+3][::(1,-1)[side]]) for j in range(len(w))))
    return tuple(out)

W=10
u=(1,)+(0,)*(W-1)
initial=(0,u,u)
def pack(state):
    b,l,r=state
    return sum(int(x)<<i for i,x in enumerate((b,)+l+r))
def at(r,h):
    if h<0: raise ValueError(h)
    seen={}
    cur=initial
    path=[]
    while len(path)<h:
        if cur in seen:
            i=seen[cur]
            return path[i+(h-i)%(len(path)-i)]
        seen[cur]=len(path)
        path.append(cur)
        cur=step(cur,r)
    return cur

positions=(1,4,5,6,13,17,18,20)
def code(state):
    return ''.join(str((pack(state)>>i)&1) for i in positions)
def decode(h,c):
    matches=[r for r in range(256) if code(at(r,h))==c]
    if len(matches)!=1: raise ValueError(matches)
    return matches[0]
def trajectory(r,t):
    # Cell -t in bit zero. Extend cone by one on each side.
    b=0
    x=1
    for i in range(t):
        z=x<<2
        if b:z|=3|(3<<(2*i+3))
        y=0
        for u in range(8):
            if (r>>u)&1:
                a,c,d=z,z>>1,z>>2
                y|=(a if u&4 else ~a)&(c if u&2 else ~c)&(d if u&1 else ~d)
        x=y&((1<<(2*i+3))-1)
        b=bit(r,b,b,b)
    return b,hex(x)
if __name__=='__main__':
    import sys,json
    h,c,k=sys.argv[1:]
    h,k=int(h),int(k)
    r=decode(h,c)
    print(json.dumps([r,code(at(r,k)),[trajectory(r,h*i) for i in (1,2,3)]]))
