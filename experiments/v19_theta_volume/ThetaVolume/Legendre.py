#!/usr/bin/env python3
"""ThetaFinal.md 付録A の有限検算。Python 3.8 以上の標準ライブラリのみを使います。"""

from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, prod


def check(test, *context):
    if not test:
        raise ArithmeticError(context)


# 大きな素数 p の証明書です。原始根候補と p-1 の相異なる素因数を記録します。
CERT = {
    20775976056991: (11, [2, 3, 5, 7, 11, 137, 21883039]),
    93899105453: (2, [2, 29, 71, 11401057]),
    31174503010397: (2, [2, 83, 93899105453]),
    436443042145559: (11, [2, 7, 31174503010397]),
    3117574865790287136126498081631: (12, [2, 3, 5, 7, 11, 37, 4283, 19513157, 436443042145559]),
    9154555829: (2, [2, 11, 17, 149, 82139]),
    62855590830506484019: (2, [2, 3, 101, 911, 12437, 9154555829]),
    2379176323437964617833169759485320392047: (5, [2, 8887, 20364889, 104572019, 62855590830506484019]),
    691224500216518532763334821724727213675010877471: (3, [2, 3, 5, 7, 11, 173, 727, 2379176323437964617833169759485320392047]),
    10400623841: (6, [2, 5, 59, 1101761]),
    227133860802703093090497911682055761173: (2, [2, 17, 1279, 1889, 2819, 11941, 13519391, 292091, 10400623841]),
    454267721605406186180995823364111522347: (2, [2, 227133860802703093090497911682055761173]),
    455098123000500868689334683729221118209850317: (2, [2, 211, 1187, 454267721605406186180995823364111522347]),
    15134847929743273813337937833691801666525323967959550372048068191: (11, [2, 3, 5, 7, 11, 326561, 136099, 323923, 455098123000500868689334683729221118209850317]),
}


@lru_cache(None)
def prove_prime(p):
    check(p >= 2, p)
    if p < 10**9:
        check(all(p % d for d in range(2, isqrt(p) + 1)), p)
        return
    a, factors = CERT[p]
    rest = p - 1
    check(pow(a, p - 1, p) == 1, p)
    for q in factors:
        check(2 <= q < p and rest % q == 0, p, q)
        prove_prime(q)
        while rest % q == 0:
            rest //= q
        check(gcd(pow(a, (p - 1) // q, p) - 1, p) == 1, p, q)
    # 各素因数 r | p で a の位数が p-1 なので r >= p です。
    check(rest == 1, p, rest)


def local(a):
    ef = 3 // gcd(3, 2 * a)
    ek = 15 // gcd(15, 2 * a)
    check(ek == 5 * ef and (2 * a * ef) % 5, a)
    rates = (F(a, 5), F(4 * a, 5))
    depth = tuple(int(x) for x in rates)
    gap = tuple(x % 1 for x in rates)
    rho = 1 - F(1, ek)
    check(sum(gap) == 1 and rho >= F(4, 5), a)
    return ef, ek, depth, gap, rho


def example(n, b, odd_part):
    h = 3 * n + 1
    w = 5 * h + 1
    A = 13**w
    t = A * b
    M = (b // 32) * (t - 1)
    check(t % 64 == 32 and t % (3 * 5 * 7 * 11) == 2 and b % 13 == 1, n)
    check(32 * prod(odd_part) == b and len(odd_part) == len(set(odd_part)), b)
    for p in odd_part + [t - 1]:
        prove_prime(p)
        check(p >= 17, p)
    check(M >= A and gcd(M, 13) == 1, M)
    ef, ek, depth, gap, _ = local(w)
    check((ef, ek, depth, gap) == (1, 5, (h, 4 * h), (F(1, 5), F(4, 5))), n)
    check((b**2 * pow(256, -1, 13)) % 13 == 3 and 2 * w % 15 == 12, n)
    short = b**9 <= A**2
    if short:
        check(M**9 < A**13, n)
    check((A * M)**3 < (13 * M)**25, n)
    print(f"n={n}, b={b}, t-1 prime, short={short}, depth13={depth}")


def main():
    count = 1 + sum((y**2 - x * (x - 1) * (x - 2)) % 3 == 0
                    for x in range(3) for y in range(3))
    check(count == 4 and -12 % 5 not in {i**2 % 5 for i in range(5)})
    print("#E(F3) = 4, Frobenius discriminant = 3 mod 5")
    for a in range(1, 5):
        print("a, e_F, e_K, depths, residues, radius =", a, *local(a))
    check(F(5, 8) > F(3, 5) and F(3, 10) - F(13, 45) == F(1, 90))
    check(F(3, 14) < F(2, 9) and 5 * F(3, 14) > 1)
    L = 64 * 3 * 5 * 7 * 11 * 13
    w = 15 * 123 + 6
    check(L == 960960 and w > 14 * 126 and 7 * 13**14 > 32 * L)
    check(2**7 * 3**5 * 5**5 * 6 < 13**8 and F(w, 90) - F(1, 2) > 20)
    check(30 <= 2**5 and 48 <= 3**4 and 480 <= 5**4)
    example(0, 4304288, [31, 4339])
    example(1, 12618464, [394327])
    example(2, 54658592, [19, 89899])
    example(3, 23381216, [730663])
    print("OK. These finite checks do not establish the asymptotic sieve.")


if __name__ == "__main__":
    main()
