import struct,os
f=open('center.bin','rb')
def get(t):
 assert t>0 and t%2
 f.seek((t//2)*16)
 u,v=struct.unpack('<QQ',f.read(16))
 return ''.join('0' if u>>i&1 else '2' if v>>i&1 else '1' for i in range(64))
def step(s):return ''.join(str(1+((a=='0')^(c=='0'))) if b=='0' else str(int(b)-1) for a,b,c in zip(s[1]+s,s,s[1:]))
def C(t):return get(t) if t%2 else step(get(t-1))
def X(t):
 z=C(t); prev=C(t-1)
 return ''.join(str(int(a!='0'))+str(int(b==c=='0'))for a,b,c in zip(z,prev,prev[1:]))
if __name__=='__main__':
 for n in range(0,26):
  t=907275-n
  print(n,C(t)[:33],X(t)[:53])
