"""Two growth episodes sharing ten successive collisions on the true seed."""
from center_particles import radius,step,bits
from csv import writer
a,b=4037,20319
x=1; rows=[]
for t in range(b+47):
    rows.append(x);x=step(x)
def turn(s):
    log=[]
    for h in range(45):
        x=rows[s+h]
        r=radius(x)
        if radius(rows[s+h-1])==1:log.append((h,r,bits(rows[s+h-1],r+2)))
        if r==2:
            assert (radius(rows[s+h+2])==2)==(not (x>>3)&1)
    return log
A,B=turn(a),turn(b)
assert A[:10]==B[:10] and [x[1] for x in A[:10]]==[4,2,6,2,8,2,2,2,10,2]
assert A[10][:2]==(40,2) and B[10][:2]==(40,8)
assert next(x[:2]for x in A[10:] if x[1]>2)==(44,4)
assert [rows[m+38]>>3&1 for m in [a,b]]==[0,1]
with open('center_fork.csv','w',newline='')as f:
    w=writer(f)
    w.writerow('offset time_A time_B r_A r_B first_diff_x A_x0_to_23 B_x0_to_23'.split())
    for h in range(-1,45):
        x,y=rows[a+h],rows[b+h];d=x^y
        w.writerow([h,a+h,b+h,radius(x),radius(y),(d&-d).bit_length()-1,bits(x,24),bits(y,24)])
print('Growth records',A,B)
