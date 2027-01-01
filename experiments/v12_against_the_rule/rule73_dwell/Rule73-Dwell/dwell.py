"""5の出現から滞在列を作る。標本番号・周番号は0始まり。NumPy使用。"""
from pathlib import Path
from collections import Counter
from itertools import product
import csv
import numpy as np
if not __debug__:raise RuntimeError("Assertions must be active")
def save(name,head,rows):
    with open(name+'.csv','w',newline='')as f:
        w=csv.writer(f);w.writerow(head.split());w.writerows(rows)
def duplicates(X,k):
    X=np.asarray(X).reshape(len(X),-1)
    # Encode each window with every byte retained (no hash comparison).
    windows=np.lib.stride_tricks.sliding_window_view((X+10).astype('B'),(k,X.shape[1]))[:,0]
    keys=np.ascontiguousarray(windows).reshape(len(windows),-1).view('V'+str(k*X.shape[1])).ravel()
    order=keys.argsort(kind='stable')
    v=keys[order]
    ix=np.flatnonzero(v[:-1]==v[1:])
    return [(int(order[i]),int(order[i+1])) for i in ix]
def key(x):return ''.join(map(str,x))
y=np.fromfile('words.bin','B')&1
M=np.flatnonzero((y[:-2]==1)&(y[1:-1]==0)&(y[2:]==1))
assert not M[0] and (np.diff(M)%3==2).all()
R=(np.diff(M)-2)//3
assert len(R)==594210 and set(R)==set(range(1,8))
U=R.reshape(-1,3)
T=U+[0,1,0]
starts=M[::3]
D=np.diff(T,axis=0)
assert (np.diff(starts)==3*(T.sum(1)+1)).all()
assert T[0].tolist()==[1,2,1]
# Independent parsing of all three block alignments.
for shift in range(3):
    phase=(2*shift)%3
    r=R[shift:];r=r[:len(r)//3*3].reshape(-1,3)
    z=y[phase:];z=z[:len(z)//3*3].reshape(-1,3)@[4,2,1]
    ix=np.flatnonzero(z==5)
    assert np.array_equal(ix*3+phase,M[shift::3])
    counts=np.array([np.add.reduceat((z==v).astype(int),ix)[:-1]for v in (1,2,4)]).T
    assert np.array_equal(counts,r+[0,1,0])
    assert np.array_equal(np.diff(ix),counts.sum(1)+1)
    print('phase',phase,'cycles',len(counts),'distinct',len(set(map(tuple,counts))))
save('cycles','cycle start_m end_m start_step A B C dA dB dC',
     ([i,starts[i],starts[i+1],7*starts[i]+3,*x,*(D[i]if i<len(D)else ['']*3)]for i,x in enumerate(T)))
Mtx=[]
for lag in [1,3]:
    m=np.zeros((7,7),int)
    np.add.at(m,(R[:-lag]-1,R[lag:]-1),1)
    Mtx.extend([[lag,i+1,*row]for i,row in enumerate(m)])
save('transitions','lag start next1 next2 next3 next4 next5 next6 next7',Mtx)
C=Counter(map(tuple,np.sign(D)))
assert len(C)==27
save('signs','signA signB signC count',([*k,n]for k,n in C.most_common()))
for i in range(3):
    q=D[:,i]
    print('ABC'[i],'increase same decrease',*(int(np.sum(np.sign(q)==j))for j in (1,0,-1)))
    assert len(set(zip(T[:-1,i],T[1:,i])))==49
print('simultaneous signs',len(C),'different changes',len(set(map(tuple,D))))
for label,X,h in [('T',T,10),('delta',D,9),('sign',np.sign(D),13),('r',R,34)]:
    pairs=duplicates(X,h)
    assert pairs and not duplicates(X,h+1)
    print(label,'max equal length',h,'pairs',len(pairs))
    for i,j in pairs:
        assert max(i,j)+h<len(X) and np.array_equal(X[i:i+h],X[j:j+h])and not np.array_equal(X[i+h],X[j+h])
        print(i,j,'next',X[i+h].tolist(),X[j+h].tolist())
pairs=duplicates(T,10)
assert len(pairs)==4
save('forks','round1 round2 m1 m2 common_history next1 next2',
     ([i,j,starts[i],starts[j],' '.join(map(key,T[i:i+10])),key(T[i+10]),key(T[j+10])] for i,j in pairs))
for sign in [1,0,-1]:
    b=(np.sign(D)==sign).all(1)
    p=np.flatnonzero(np.diff(np.r_[False,b,False]));n=p[1::2]-p[::2];h=n.max();i=p[2*n.argmax()]
    print('common sign',sign,'most consecutive steps',h,'example',i,list(map(key,T[i:i+h+1])))
print('first 12 T',list(map(key,T[:12])))
print('end marker',starts[-1],'r frequency',np.bincount(R)[1:])
print('r mean',R.mean(),'T average',T.mean(axis=0))
print('normalized triples and aligned counts')
s=key(R)
for pat in ['15','52','57','51','141','1234','124567','172']:
    print(pat,s.count(pat)if pat!='141' else sum(s.startswith(pat,i)for i in range(len(s))), 'aligned m=0',sum(s.startswith(pat,i)for i in range(0,len(s),3)))

