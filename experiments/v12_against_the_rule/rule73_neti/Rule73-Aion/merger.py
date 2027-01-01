from pathlib import Path
def step(x):
    return ''.join('1' if x[k:k+3] in ('000','011','110') else '0' for k in range(len(x)-2))
def seven(x):
    x+='10000000101'
    for _ in range(7):x=step(x)
    return x
a,b=6738,1212463
A,B=(format(x,'034b')for x in (15169628843,15168937995))
assert A[:-20]==B[:-20] and A[-5:]==B[-5:] and A[-6]!=B[-6] and A[-20]!=B[-20]
assert seven(A)==seven(B)
print(a,A,b,B,'same output',seven(A))
if Path('wall512.bin').exists():
    with open('wall512.bin','rb')as f:
        for m,w in [(a,A),(b,B)]:
            f.seek(64*m)
            assert format(int.from_bytes(f.read(64),'little')%2**34,'034b')==w
# Stronger. Even the two differences with wall-independent common context
# vanish in 5 steps: differences begin at depth 6 and end at depth 20,
# so the entire affected region after 5 steps is depths 1..25.
# For this, take depths 30 down through -4 (old wall at depth 0).
s,t=(s[-30:]+'10000' for s in (A,B))
for h in range(5):
    assert s!=t
    s,t=step(s),step(t)
assert s==t and len(s)==25
print('At step 5, on all possibly affected sites:',s)
