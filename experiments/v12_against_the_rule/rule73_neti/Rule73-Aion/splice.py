from local import ok,trace
from preimage import pred
import csv
if __name__=='__main__':
 log=[]
 for fn,H in [('record.txt',182),('windows.txt',134)]:
    vals=[(int(s.split()[0]),int(s.split()[1],16)) for s in open(fn)]
    for (i,x),(j,y) in [vals,vals[::-1]]:
        prev=None
        for d in range(1,257):
            z=y^((y^x)&((1<<d)-1))
            if z in (x,y,prev):continue
            prev=z
            legal=ok(z,512)
            bad=pred(z,512) if legal else -1
            log.append([i,j,d,legal,bad])
        sub=[u for u in log if u[0]==i]
        print(i,j,len(sub),sum(u[3]for u in sub),sum(u[4]>0 for u in sub),sum(u[4]==0 for u in sub))
        print('examples',sub[:6])
 with open('splice.csv','w')as f:
    csv.writer(f).writerows([['near','deep','depth','passes_parity','impossible_at_minus1_if_parity_0_if_unknown']]+log)
