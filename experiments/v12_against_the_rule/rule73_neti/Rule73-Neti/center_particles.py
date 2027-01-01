"""Single-black Rule 73, exact motion of both edges of the central constant interval."""
from collections import Counter
from csv import writer
def step(x):
    # Bit i is position +i. Negative coordinates are mirror images.
    # Python's unbounded complement carries the uniform exterior.
    left=(x<<1)|((x>>1)&1);right=x>>1
    return ~(left|x|right)|(x&(left^right))

def radius(x):
    u=x^(-(x&1))
    assert u
    return (u&-u).bit_length()-1
def bits(x,d):
    return format(x&((1<<d)-1),'0%db'%d)[::-1]
def collisions(T):
    x=1;result=[]
    for t in range(T):
        r=radius(x)
        y=step(x);s=radius(y)
        assert (x&1)==1-t%2
        if r>1:
            assert s==r-1
        else:
            assert t%2==0 and s%2==0
            prefix=bits(x,s+2)
            assert prefix[:-2]=='10'*(s//2) and prefix[-2:] in ['00','11']
            if result:
                prev= result[-1]
                assert t+1==prev[0]+prev[1]
                if prev[1]>=4:assert s==2
            result.append((t+1,s,2*s-1,prefix))
        x=y
    return result
def main(T=100000):
    a=collisions(T)
    with open('central_collisions.csv','w',newline='')as f:
        writer(f).writerows([['time','r','total_width','previous_row_from_origin']]+a)
    peaks=[e for e in a if e[1]>2]
    print('collisions, large',len(a),len(peaks))
    print('r, count',sorted(Counter(y[1]for y in a).items()))
    maxlen=1;run=1
    for x,y in zip(peaks,peaks[1:]):
        run=run+1 if y[1]>x[1] else 1
        maxlen=max(maxlen,run)
    print('longest strictly increasing run (r>2)',maxlen)
    print('runs r=4,6,8,10')
    for i in range(len(peaks)-4):
        if [v[1]for v in peaks[i:i+4]]==[4,6,8,10]:
            print(peaks[i:i+5])
    for row in a:
        if 20319<=row[0]<=20359:print(*row)
if __name__=='__main__':
    main()
