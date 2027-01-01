from local import *
rows=[int(z.split()[-1],16) for z in open('windows.txt')]
def gap(x,y):
    return next((k for k,(a,b) in enumerate(zip(trace(x,512,134),trace(y,512,134))) if (a^b)&1),None)
print('Depth 66 colors:',*[x>>65&1 for x in rows])
for i,j,h in [(1,66,94),(0,80,134),(0,106,134),(1,93,134),(1,97,134),(1,123,134)]:
    x=rows[i];y=x^(1<<(j-1))
    assert ok(y,512) and gap(x,y)==h
    print('row',i,'single flip',j,'first y change',h)
# Check that there cannot be 6 consecutive zeros outside the marker.
table=[5,3,1,10,9,8,5,12,4,10,6,2]
for t in range(4):
    z=''.join(str((i>>t)&1) for i in table)
    assert '000000' not in str(int(t%2==0))+'0'+z*2
    print('t mod 4',t,'z=2..13',z)
