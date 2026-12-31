"""Minimum necessary height in each sign pattern, using the forced transitions.
No clock data are simulated. Python 3 standard library.
"""
from math import ceil
words={3:'0011',28:'0011001122',33:'001100110022',60:'00110011001122',
       62:'00110011220022',68:'0011001100221122',90:'0011001100220022',122:'0011001122001122'}
def allowed(u,v):
    if u=='H': return v in 'HD'
    if u=='D': return v=='A'
    return v in 'HAn'
def weight(s):
    # A = +1, n = -1 (or lower), H = +4 or more, D = forced -1
    ans=0
    for a0 in 'HADn':
        d={a0:0}
        for x in s:
            dn={}
            for u,score in d.items():
                for v in ('HA' if x=='+' else 'Dn'):
                    if allowed(u,v):
                        dn[v]=max(dn.get(v,-1),score+(v=='H'))
            d=dn
        ans=max(ans,d.get(a0,0))
    return ans
if __name__=='__main__':
    for i,w in words.items():
        a=list(map(int,w[::2]))
        s=''.join('+' if (a[(j+1)%len(a)]-a[j])%3==1 else '-' for j in range(len(a)))
        # A maximum weighted periodic path uses at most 4 copies,
        # by deleting cycles of less than maximal mean weight.
        d=max(weight(s*j)/j for j in range(1,5))
        m=s.count('-')
        print(i,s,d,1+3*ceil((6*len(a)+2*m)/(3*d)))
