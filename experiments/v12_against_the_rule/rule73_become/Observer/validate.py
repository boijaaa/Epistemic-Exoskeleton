import numpy as np
w=np.memmap('wall512.bin','<u8','r').reshape(-1,8)
assert len(w)==5501750
for start in range(0,len(w)-1,50000):
    end=min(start+50000,len(w)-1)
    y=w[start:end]; target=w[start+1:end+1]
    a=np.zeros((len(y),9),dtype='<u8')
    a[:,:8]=y<<11
    a[:,0]|=0b10000000101
    a[:,1:]|=y>>53
    for _ in range(7):
        b=a>>1; b[:,:-1]|=a[:,1:]<<63
        c=a>>2; c[:,:-1]|=a[:,1:]<<62
        a=~(a|b|c)|(b&(a^c))
    assert np.array_equal(a[:,:7],target[:,:7])
    assert not np.any((a[:,7]^target[:,7])&((1<<61)-1))
print('Every successive pair agrees on the 509 determined cells.')
# Independent direct update from the seed for 12,001 samples, including early padded rows.
K=12001
x=1
for t in range(7*K):
    if t%7==3:
        m=t//7
        z=(x>>0)
        # left to right, stored at bits 0..2t, so reverse 512
        last=t+4*m-5
        sl=(x << max(0,511-last))>>max(0,last-511)
        if last<511 and t%2:sl|=(1<<(511-last))-1
        sl|= ((1<<512)-1)<<(2*t+1+511-last) if t%2 and 2*t<last else 0
        assert int.from_bytes(w[m].tobytes(),'little')==int(format(sl%2**512,'0512b')[::-1],2),m
    full=(1<<(2*t+3))-1
    b=x<<1
    if t%2:b|=1|(1<<(2*t+2))
    a=(b<<1)|(t%2);c=(b>>1)|((t%2)<<(2*t+2))
    x=(~(a|b|c)|(b&(a^c)))&full
print('Direct seed evolution agrees with first',K,'samples, 512 bits each.')
