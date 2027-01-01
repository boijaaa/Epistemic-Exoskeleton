"""Cross-check the asymmetric left/right convention against explicit arrays."""
from worker import at,trajectory
for r in range(256):
    bg=0
    row=[1]
    for t in range(70):
        pad=[bg]*10
        l=tuple((row+pad)[:10])
        rr=tuple((row[::-1]+pad)[:10])
        assert at(r,t)==(bg,l,rr)
        assert trajectory(r,t)==(bg,hex(int(''.join(map(str,reversed(row))),2)))
        z=[bg,bg]+row+[bg,bg]
        row=[(r>>(4*x+2*y+w))&1 for x,y,w in zip(z,z[1:],z[2:])]
        bg=(r>>(7*bg))&1
print('256 rules, times 0..69: direct arrays agree with both edges, background and full rows')
