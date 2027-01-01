from local import *
import csv,sys
# earlier, later, offset of splice in the two histories
cuts=[(417426,5501478,0),(1239288,4422561,84),(2820234,3419286,111),(1031151,4609734,24),(3203118,5347311,191)]
if 'generate' in sys.argv:
    with open('wall512.bin','rb') as f,open('seams.txt','w') as out:
        for i,j,h in cuts:
            for k in [i+h,j+h]:
                f.seek(k*64); b=f.read(64); assert len(b)==64
                print(k,hex(int.from_bytes(b,'little')),file=out)
w={int(k):int(x,16)for k,x in (s.split() for s in open('seams.txt'))}
with open('seams.csv','w')as f:
    wr=csv.writer(f)
    wr.writerow('name I J common_depth first_difference_z first_difference_y sample predicted actual guaranteed_width'.split())
    for idx,(i,j,h) in enumerate(cuts):
        x,y=w[i+h],w[j+h]
        r=trace(x,512,168);s=trace(y,512,168)
        def delay(k):return next(t for t,(a,b) in enumerate(zip(r,s)) if ((a^b)>>k)&1)
        d=delay(0)
        assert d==[134,133,142,163,54][idx]
        item=['outer' if idx==0 else 'V'+str(idx),i+h,j+h,distance(x^y)-1,delay(3),d,j+h+d,r[d]&1,s[d]&1,3*d-47]
        print(*item);wr.writerow(item)
