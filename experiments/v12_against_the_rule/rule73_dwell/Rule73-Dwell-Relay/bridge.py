"""Follow the 124/151 responses on suffixes of the same ten rounds, with a jump."""
import numpy as np,csv
from first import parse
w=np.fromfile('words.bin','B')
S,T=parse(w&1)
core=[121,153,121,121,473,121,121,141,121]
occ=[j for j in range(1,len(T)-10)if T[j:j+9]==core]
assert occ==[117002,202196,323709]
print('before and after 9-round word')
for j in occ:print(j-1,T[j-1],T[j+9],T[j+10])
assert [T[j+9:j+11] for j in occ]==[[151,341],[124,321],[151,321]]
assert [T[j-1]for j in occ]==[241,121,121]
assert [int(w[S[j+10]+13]>>3)&1 for j in [occ[0],occ[2]]]==[1,0]
target=[121]+core
cut=0;result=[]
for k in (1,2,3,4,5,6,10):
    W=target[-k:]
    first={}
    for j in range(cut,len(T)-k):
        x=T[j+k]
        if x not in (124,151) or T[j:j+k]!=W:continue
        i=first.get(275-x)
        if i is not None and i+k<j:
            a,b=S[i+k]+7,S[j+k]+7
            assert (w[a]>>3&1)==(T[i+k]==151)
            assert (w[b]>>3&1)==(T[j+k]==151)
            result.append([k,cut,i,j,T[i+k],T[j+k],j+k+1,' '.join(map(str,W))])
            cut=j+k+1
            break
        first.setdefault(x,j)
    else:raise AssertionError(k)
assert result[-1][2:4]==[202195,323708]
with open('bridge.csv','w',newline='')as f:
    o=csv.writer(f)
    o.writerow('depth cut a b next1 next2 end common'.split());o.writerows(result)
for r in result:print(*r)
