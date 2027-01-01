import sys
from periodic import words
q=int(sys.argv[1])
# Generate each phase-aligned q-word, once modulo rotation. Also include nonprimitive words.
for p in range(1,q+1):
    if q%p==0:
        for s in words(p):print(s*(q//p))
