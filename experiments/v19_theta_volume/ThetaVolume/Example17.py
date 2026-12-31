"""Independent numerical check of the n=17 certificate. Python 3.8+ standard library."""
from math import gcd, isqrt
from decimal import Decimal, getcontext

def require(value):
    if not value:
        raise ArithmeticError("failed check")

c = 10063987
b = 32 * c
A = 13 ** 261
T = A * b - 1
require(all(c % i for i in range(2, isqrt(c)+1)))
require(10**299 <= T < 10**300)
require((T+1)%64 == 32 and (T+1)%1155 == 2 and b%13 == 1)
require(T%2 == T%3 == 1 and T < (A-1)**2)
require(13**261 <= c*T < 13**275)
require(A**3 > 13**205*(c*T)**2)
require(divmod(261,5) == (52,1) and divmod(4*261,5) == (208,4))

def mul(x,y):
    a,b = x
    c,d = y
    return (a*c + 3*b*d)%T,(a*d+b*c)%T

def power(n):
    a,z = (1,0),(2,1)
    while n:
        if n%2:
            a = mul(a,z)
        n >>= 1
        z = mul(z,z)
    return a

require(power(T+1) == (1,0))
require(gcd(power((T+1)//13)[1],T)==1)
getcontext().prec=60
L = Decimal(13).ln()
Y = Decimal(c*T).ln()
P = L+Y
H = 2*(261*L+Y)
N = 3*H/20-P/2
require(20*L < N < 2*P)
print("c =",c)
print("T =",T)
print("T digits =",len(str(T)))
print("H =",H)
print("Exterior strict upper bound =",20*L)
print("Required =",N)
print("Interior lower bound =",2*P)
print("Certificates passed. See Prime.lean for the proof of primality.")
