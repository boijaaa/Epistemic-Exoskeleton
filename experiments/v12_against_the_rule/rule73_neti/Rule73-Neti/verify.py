"""Short proof checks. No saved binary trajectory required."""
from peel import necessity,prove_table
import six,twelve,fortyfour,realchain,basics,tri,parity
necessity()
prove_table()
six.prove()
for p in ('100011111000','111000100011'):twelve.test(p)
tri.prove()
parity.parity(2)
realchain.validate()
fortyfour.proof()
print('All short checks passed.')
