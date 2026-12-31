"""Independently evolve saved periodic and reflected antecedents."""
from pathlib import Path
def step(x):
    return ''.join(str(int(u)-1 if u!='0' else 1+int((x[i-1]=='0')^(x[(i+1)%len(x)]=='0'))) for i,u in enumerate(x))
for d,w,s in [(3,'001111111001','001000'),(4,'010010100100','211120')]:
    for z in [w,w[6:]+w[:6]]:
        print('antecedent',z)
        for t in range(d):
            assert (z[-1]=='0')==bool((1-d+t)%2)
            z=step(z)
            print(z)
        assert z==s*2
for name in ['mirror','period']:
    for row in Path(name+'.txt').read_text().splitlines():
        n,s,_,d,x,done=row.split();n=int(n);d=int(d)
        z=x+x[-2:0:-1] if name=='mirror' else x
        for i in range(d):
            if name=='mirror':assert z[0]==str((d-i)%2)
            if name=='mirror' and d-i==(3 if s=='001000' else 4):
                w='001111111001' if s=='001000' else '010010100100'
                assert z[1:]+z[0] in [a*(n//6) for a in [w,w[6:]+w[:6]]]
            z=step(z)
        if name=='mirror':
            assert z[1:]+z[0]==s*(n//3)
        else:
            assert z==s*(n//6)
            assert step(z[3:]+z[:3])=='211120'*(n//6)
print('OK')
