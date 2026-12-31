"""Exact finite transducer for short binary masks preceding A and B."""
from functools import lru_cache

def test(s,d,m):
    phase0=(1-d)%2       # center rings at target; input phase
    masks=[m,m[6:]+m[:6]]
    assert all(m!=m[k:]+m[:k] for k in range(1,12))
    def feed(chain,b):
        out=[];mid=None
        for k in range(d):
            if k==len(chain):
                out.append(((phase0+k)%2,b))
                return tuple(out),None,mid
            left,a=chain[k]
            out.append((a==0,b))
            b=a-1 if a else 1+(left^(b==0))
            if not k:mid=str(b)
        return tuple(out),str(b),mid
    Q=[((),0,3)]
    seen=set(Q);bad=set();first=set();edges={}
    for q in Q:
        chain,phase,flags=q
        nxt=[]
        for b in range(3):
            z,c,mid=feed(chain,b)
            if c!=None and c!=s[(phase-d)%6]:continue
            u=flags if mid is None else sum(1<<a for a in range(2) if ((flags>>a)&1) and masks[a][(phase-1)%12]==mid)
            key=(z,(phase+1)%12,u)
            nxt.append(key)
            if not u:
                bad.add(key)
                if flags:first.add(key)
            if key not in seen:
                seen.add(key);Q.append(key)
        if not flags:edges[q]=nxt
    # A cycle beyond a mask failure would contradict necessity.
    @lru_cache(None)
    def tail(q):
        return max((1+tail(v) for v in edges[q]),default=0)
    b=max(map(tail,first))
    print('target',s,'depth',d,'mask',m,'states',len(Q),'failed',len(bad),'tail',b,'lost',b+2-d)
    return b+2-d
if __name__=='__main__':
    test('001000',4,'001111111001')
    test('211120',5,'010010100100')
