"""Periodic scalar words that could contain 51, given the predecessor/successor test."""
from itertools import product
def candidates(k):
    if k<=3:return []  # block 3511 or 3512 cannot occur with period <=3
    words=set()
    for prefix in ['3511','3512']:
        for t in product('1234567',repeat=k-4):
            w=prefix+''.join(t)
            if '61' in w+w or '71' in w+w:continue
            if any(w[i:]+w[:i]==w for i in range(1,k)):continue
            words.add(min(w[i:]+w[:i]for i in range(k)))
    return sorted(words)
if __name__=='__main__':
    for k in range(4,10):
        for w in candidates(k):print(w)
