"""Exact matches and disjoint chains retaining nested histories.
At each length and word retain only the earliest finishing chain.
Fixed variants first partition by the original ternary digit and its threshold,
or demand both entire follower triples unchanged.
"""
import sys,csv
from collections import defaultdict
from itertools import combinations
from bisect import bisect_left,bisect_right
import numpy as np
from first import parse,base
from gates import channel
def analyze(t):
    T=tuple(t)
    # only store predecessor pointers for successful chains
    prev={};paths=[None,None,None]
    data=[]
    cert=[]
    records=[]
    for k in range(1,100):
        groups=defaultdict(list)
        for i in range(len(T)-k): groups[T[i:i+k]].append(i)
        cur={};stats=[0]*5;best=[None]*3
        for w,ii in groups.items():
            if len(ii)<2:continue
            stats[0]+=1
            pos=defaultdict(list)
            for j in ii:pos[T[j+k]].append(j)
            if len(pos)==1:continue
            stats[1]+=1
            if k>=10:
                for i,j in combinations(ii,2):
                    if T[i+k]==T[j+k]: continue
                    a,b=channel(T[i+k],T[j+k])
                    records.append((k,i,j,' '.join(map(str,w)),T[i+k],T[j+k],a+1,b))
            parent=prev.get(w[1:],{})
            if k>1 and None not in parent: continue
            got={}
            def extend(ky,X,Y):
                if k>1 and ky not in parent:return
                previous=parent.get(ky,())
                cut=previous[-1][1]+k if k>1 else 0
                for A,B in ((X,Y),(Y,X)):
                    lo=bisect_left(A,cut)
                    if lo>=len(A):continue
                    i=A[lo]
                    r=bisect_right(B,i+k)
                    if r==len(B):continue
                    j=B[r]
                    old=got.get(ky)
                    if old is None or (j,i)<(old[-1][1],old[-1][0]):
                        got[ky]=previous+((i,j),)
            if k==1 or any(isinstance(a,int)for a in parent):
                for x,y in combinations(sorted(pos),2):
                    # exact output pairs as integers
                    extend(x*1000+y,pos[x],pos[y])
                    extend(channel(x,y),pos[x],pos[y])
                    extend(None,pos[x],pos[y])
            else:
                # Still test unrestricted and threshold-locked extensions
                for x,y in combinations(sorted(pos),2):
                    extend(channel(x,y),pos[x],pos[y]);extend(None,pos[x],pos[y])
            if got:
                assert None in got
                cur[w]=got
                for ky,p in got.items():
                    z=0 if ky is None else 1 if type(ky)==tuple else 2
                    stats[z+2]+=1
                    if best[z] is None or p[-1][1]<best[z][-1][1]:best[z]=p
        for z,p in enumerate(best):
            if p:paths[z]=p
        data.append([k,*stats])
        print('depth repeated split inherited same_test same_pair',*data[-1],flush=True)
        prev=cur
        if not stats[0]:break
    for z,path in enumerate(paths):
        prev=(); ky=None;cut=0
        for k,(a,b) in enumerate(path,1):
            w=T[a:a+k];x=T[a+k];y=T[b+k]
            assert a>=cut and b>a+k and w==T[b:b+k] and w[1:]==prev and x!=y
            key=(None,channel(x,y),sorted([x,y]))[z]
            if k>1:assert ky==key
            ky=key;prev=w
            cert.append([('suffix','threshold','pair')[z],k,cut,a,b,' '.join(map(str,w)),x,y,b+k+1])
            cut=b+k+1
    for name,head,rows in [('depths','depth repeated splitting any fixed_threshold fixed_outputs',data),
        ('paths','test depth cut a b common next1 next2 end',cert),
        ('matches','depth a b common next1 next2 component minimum_corrected',records)]:
        with open(name+'.csv','w',newline='') as f:
            v=csv.writer(f);v.writerow(head.split());v.writerows(rows)
    return data,records
if __name__=='__main__':
    y=np.fromfile(sys.argv[1],'B')&1
    _,T=parse(y)
    analyze(T)
