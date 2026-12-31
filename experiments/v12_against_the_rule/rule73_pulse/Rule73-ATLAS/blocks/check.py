from functools import lru_cache
def data(T):
 a=[1]+[0]*(T+4)
 for t in range(T+1):
  b=[a[1]]+a+[a[-1]]
  c=[int(4*x+2*y+z in (0,3,6)) for x,y,z in zip(b,b[1:],b[2:])]
  if t%2:
   w=tuple(x*(1+y) for x,y in zip(a[2:13:2],c[2:13:2]))
   raw=tuple(a[1:13]);two=tuple(a[3:13:3]+c[3:13:3])
   yield t,w,raw,two
  a=c
A,B=(0,0,1,0,0,0),(2,1,1,1,2,0)
def show(w):return ''.join(map(str,w))
def minim(yes,no,m):
 dset={sum(1<<i for i in range(m) if x[i]!=y[i]) for x in yes for y in no}
 small=[x for x in dset if not any(y!=x and y&x==y for y in dset)]
 candidates=[i for i in range(1<<m) if all(i&x for x in small)]
 if not candidates:return None
 size=min(x.bit_count() for x in candidates)
 return (size, [''.join('abcdefghijkl'[i] for i in range(m) if (x>>i)&1) for x in candidates if x.bit_count()==size])
def adaptive(yes,no,m):
 @lru_cache(None)
 def c(y,n):
  if not y or not n:return 0
  res=m+1
  for k in range(m):
   values={x[k] for x in y+n}
   if len(values)<2:continue
   res=min(res,1+max(c(tuple(x for x in y if x[k]==a),tuple(x for x in n if x[k]==a)) for a in values))
  return res
 return c(tuple(sorted(yes)),tuple(sorted(no)))
def test(T):
 rows=list(data(T))
 print('through', T)
 for target in ((A,),(B,),(A,B)):
  print([show(x) for x in target])
  for j,m in enumerate((6,12,8),1):
   yes,no=({x[j] for x in rows if (x[1] in target)==v} for v in (True,False))
   print('columns',m,minim(yes,no,m),'adaptive',adaptive(yes,no,m))
if __name__=='__main__':test(2173)
