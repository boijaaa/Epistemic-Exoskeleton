from pathlib import Path
import itertools,sys
def words(n,remaining=63,s=''):
    if n==0:
        yield min(s[j:]+s[:j]for j in range(len(s))if s[j]=='1')
    else:
        for a in range(1,8):
            if 2+3*a+5*(n-1)<=remaining:yield from words(n-1,remaining-2-3*a,s+'10'+'100'*a)
L=[sorted(set(words(3*k,69 if k==1 else 63)))for k in range(1,5)]
assert list(map(len,L))==[119,1866,559,2]
A=sum(L,[])
if sys.argv[1]=='input':
    print(*A,sep='\n')
else:
    data=[s.split() for s in Path('all.out').read_text().splitlines()]
    assert [x for x,d,p in data]==A
    D={x:int(d)for x,d,p in data}
    hard=[x for x in A if D[x]<0]
    assert sorted(map(len,hard))==[54,54,57,60]
    if sys.argv[1]=='hard':
        print(*hard,sep='\n')
    else:
        addon=[s.split()for s in Path('all-hard.out').read_text().splitlines()]
        assert [x for x,d,p in addon]==hard
        D.update({x:int(d) for x,d,p in addon})
        print('number of rounds, candidates, eliminated, maximum width, remaining')
        for k,S in enumerate(L,1):
            print(k,len(S),sum(D[x]>0 for x in S),max(D[x] for x in S),[len(x)for x in S if D[x]<0])
        assert all(d>0 for d in D.values())
        assert [max(D[x]for x in S)for S in L]==[1776,936,2614,108]
        print('Extra',[(len(x),D[x]) for x in hard])
