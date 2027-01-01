def get(path):
    return dict(line.split() for line in open(path))['262144']
u,v=get('rows.txt'),get('past.txt')
def bit(s):return int(s in ('000','011','110'))
for x in (695,713):
    i=x-512
    s=v[i+1:i+4]
    y=bit(u[i-1:i+2])
    assert int(u[i+1])==bit(s)
    assert u[i-26:i+1]=='000100000111000100000100000'
    assert (s,y)==(('000',0) if x==695 else ('010',1))
    print('x',x,'through current',u[i-26:i+1],'previous',s,'right now',u[i+1],'next',y)
