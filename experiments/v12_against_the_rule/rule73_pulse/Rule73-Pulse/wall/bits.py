import itertools
lines=open('triple.txt').readlines()[1:16]
for n in [*range(1,13),16]:
 for z in itertools.product('01',repeat=n):
  s=''.join(z)
  if any(s>=s[i:]+s[:i] for i in range(1,n)):continue
  print(s*15)
  for x in s:
    for l,v in zip(lines,'100111200112'+('122' if x=='0' else '210')):print(l.split()[-1]+v)
