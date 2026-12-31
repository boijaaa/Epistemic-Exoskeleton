import csv
def step(s):
    n=len(s)
    return ''.join(str((73 >> int(s[i-1]+s[i]+s[(i+1)%n],2))&1) for i in range(n))
with open('phases.csv','w') as f:
    w=csv.writer(f)
    w.writerow(['id','n','t','rotation','pattern'])
    for k,line in enumerate(open('enum.txt'),1):
        n,d,T,a,s=line.split()
        n,d,T,a=map(int,(n,d,T,a))
        orig=s
        seen=set()
        for t in range(T):
            for r in range(0,n,2):
                z=s[r:]+s[:r]
                if z not in seen:
                    w.writerow([k,n,t,r,z]);seen.add(z)
            s=step(s)
        assert orig==s and len(seen)==a
