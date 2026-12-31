# Companion arithmetic checks for right73, W_big and wall_has from wall73.lean.
tab=[5,3,1,10,9,8,5,12,4,10,6,2]
assert all((tab[(r-1)%12]>>(r%4)&1)==0 for r in range(12))
def step(s):
    return ''.join('1' if s[i:i+3] in ('000','011','110') else '0' for i in range(len(s)-2))
s='10000000101011100'
for i in range(8):
    assert s[7-i]=='0'
    s=step(s)
# m=2..4 explicit. Initial word length covers all inspected cones.
s='0'*60+'1'+'0'*60
for v in range(32):
    for m in (2,3,4):
        if 4*m-2<=v<=7*m+3:
            assert s[60-v+4*m-1]=='0'
    s=step(s)
print('wall arithmetic checks passed')
