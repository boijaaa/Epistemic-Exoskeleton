"""No data files or external packages needed. Direct infinite Rule 73."""
def test():
    m1,m2=2792,3028
    x=1; outputs=[[],[]]; rows=[]; borders=[]
    for t in range(7*(m2+49)+4):
        if t%7==3:
            m=t//7; a=4*m-4
            if m<=4:
                borders.append(''.join(str(x>>abs(a+j)&1)for j in range(11)))
            for idx,j in enumerate((m1,m2)):
                if m==j:rows.append(f'{(x>>(a-49))&((1<<49)-1):049b}'[::-1])
                if j<=m<=j+49: outputs[idx].append(str(x>>(a-1)&1))
        # Python's unbounded signed ints encode the alternating infinite tail.
        l=x<<1|((x>>1)&1); r=x>>1
        x=~(l|x|r)|(x&(l^r))
    assert rows[0]==rows[1]
    assert outputs[0][:-1]==outputs[1][:-1] and outputs[0][-1:] == ['0'] and outputs[1][-1:]==['1']
    for i,j in enumerate((m1,m2)):
        print('m',j,'t',7*j+3,'x',4*j-53,'..',4*j-5,'W',rows[i])
        print('y(0..49)',''.join(outputs[i]),'end t',7*(j+49)+3,'x',4*(j+49)-5)
    print('initial borders',borders)
    assert borders[1:]==['10000000101']*4
    def seven(s):
        for _ in range(7):s=''.join(str(73>>int(s[i:i+3],2)&1)for i in range(len(s)-2))
        return s
    for i in range(32):
        u=f'{i:05b}'
        assert seven(u+borders[0])==seven(u+borders[1])
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use Python without -O')
    test()
