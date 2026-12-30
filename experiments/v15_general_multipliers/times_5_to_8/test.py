"""Check visible examples independently and validate the finite induction data."""
from recipe import *
def certify(b,m,w,y,count_names=True):
    """Recover all constraints from the visible word and output only.
    Primary columns: one variable per block, plus one (digit, name) per occurrence.
    A candidate row chooses a name for one block. Count exact covers modulo renaming.
    """
    scenes=list(zip(w,y))
    assert all(0<=d<b for d in w+y)
    S=set(scenes)
    assert S==set(scenes[:-1]) and len(S)==b*m
    assert all(sum(d==p for d,_ in S)==m for p in range(b))
    parent={x:x for x in S}
    def find(x):
        while x!=parent[x]:
            x=parent[x]
        return x
    nxt={}
    for x,z in zip(scenes,scenes[1:]):
        parent[find(z)]=find(nxt.setdefault(x,z))
    blocks=defaultdict(set)
    for d,o in sorted(S):
        a=blocks[find((d,o))]
        assert d not in a
        a.add(d)
    groups=list(blocks.values())
    assert len(groups)==1+2*b*m-len(w)
    if not count_names: return sorted(tuple(sorted(g)) for g in groups)
    n=len(groups)
    anchor=0
    cover=[0]*(n+b*m)
    rows=[]
    for i,g in enumerate(groups):
        choices=range(m)
        if 0 in g:
            choices=[anchor];anchor+=1
        for c in choices:
            j=len(rows)
            bits=1<<i
            cover[i]|=1<<j
            for d in g:
                t=n+d*m+c;cover[t]|=1<<j;bits|=1<<t
            rows.append(bits)
    assert anchor==m
    def indices(bits):
        while bits:
            low=bits&-bits
            yield low.bit_length()-1
            bits-=low
    conflict=[]
    for a in rows:
        q=0
        for j in indices(a):q|=cover[j]
        conflict.append(q)
    def count(rem,available):
        if not rem:return 1
        best=m+1
        for i in indices(rem):
            p=available&cover[i];s=p.bit_count()
            if s<best:
                if not s:return 0
                best=s;options=p
                if s==1:break
        total=0
        for j in indices(options):
            total+=count(rem^rows[j],available&~conflict[j])
            if total>=2:break
        return total
    return count((1<<len(cover))-1,(1<<len(rows))-1)


def encode(w):
    return ''.join("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"[d] for d in w[::-1])

def check_visible(b,m,word,do_count,old=False):
    y=output(b,m,word)
    assert len(word)==length(b,m)==1+2*b*m-cap(b,m)
    def value(w):
        n=0
        for x in reversed(w):n=b*n+x
        return n
    assert value(y)==value(word)*m%(b**len(word))
    if old or (b,m) not in SMALL:
        Q=OLD[str(m)] if old else pattern(b,m)
        D=plan(b,m,old)[1]
        blocks=sorted(tuple(sorted(D[i] for i in g)) for row in Q for g in row)
        assert blocks==certify(b,m,word,y,False)
    if do_count:
        assert certify(b,m,word,y)==1
    return y

def run():
    import csv
    for key in BANDS:layout(*key)
    assert len(PLANS)==59
    for key,(R,D,J) in PLANS.items():
        m,b=map(int,key.removeprefix('old').split(','))
        verify(b,m,R,D,J,key.startswith('old'),b!=10 or m==5)
    print('Base certificates:',len(PLANS)-4,'plus 4 relabeled b=11; layouts:',len(BANDS))
    # Each residue class needed by the proof has a valid starting Plan.
    for m in range(5,9):
        starts=range(7,17) if m==5 else [10]+list(range(9,9+2*m,2))+list(range(12,12+2*m,2))
        for b in starts:
            assert f'{m},{b}' in PLANS
            if b!=10 or m==5:
                R,D,J=extend(b,m,*plan(b,m))
                verify(b+2*m,m,R,D,J)
    with (ROOT/'original11.csv').open() as f:
        for d in csv.DictReader(f):
            m=int(d['multiplier'])
            w=[int(x,11) for x in d['input'][::-1]]
            y=output(11,m,w)
            assert len(w)==length(11,m) and encode(y)==d['output']
            assert certify(11,m,w,y,False)==sorted(tuple(sorted(g)) for L in OLD[str(m)] for g in L)
            assert certify(11,m,w,y)==1
            w=example(11,m,True)
            check_visible(11,m,w,True,True)
    print('Old 11: original, re-embedded and checked from digits alone')
    lines=[];samples=[];count=0
    for m in range(5,9):
        for b in list(range(m+1,121))+[200,257]:
            w=example(b,m)
            do_count=b<=15
            y=check_visible(b,m,w,do_count)
            count+=do_count
            lines.append([m,b,len(w),cap(b,m),'direct' if (b,m) in SMALL else 'Plan','1' if do_count else ''])
            if b<=15:
                samples.append([b,m,'series',len(w),encode(w),encode(y)])
            if b==11:
                v=example(11,m,True)
                samples.append([b,m,'old partition + Plan',len(v),encode(v),encode(output(11,m,v))])
        print('x',m,'all bases',m+1,'..120 plus 200,257 OK',flush=True)
    print('Series cases:',len(lines),'exact-cover counts:',count)
    return [('checks.csv',['multiplier','base','length','groups','route','exact_cover_count'],lines),
            ('examples.csv',['base','multiplier','route','length','input','output'],samples)]

if __name__=='__main__':
    import csv,sys
    for name,head,data in run():
        if '--write' in sys.argv:
            with (ROOT/name).open('w',newline='') as f:
                writer=csv.writer(f,lineterminator='\n')
                writer.writerow(head);writer.writerows(data)
        else:
            with (ROOT/name).open() as f:
                assert list(csv.reader(f))==[head]+[list(map(str,row)) for row in data]
    print('PASS')
