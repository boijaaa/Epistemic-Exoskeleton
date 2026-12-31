"""Exact arithmetic tests. Run with Python 3.10+ and no external dependencies."""
import argparse
import hashlib
import itertools
import json
import math
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path

BASE = ((0, 1, 2), (0, 48, 96), (0, 1, 96), (1, 2, 96))
EXT = ((0, 1, 2, 3, 4), (0, 1, 2, 3, 96))
OLD_SHA = "5fe5250be128ce547b9d82158731f30bbfd53bf0751cd9aff8ebb95088db37a4"
ONE = (1, 0)


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def scale(n, z):
    return n*z[0], n*z[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def power(z, k):
    out = ONE
    for _ in range(k):
        out = mul(out, z)
    return out


def norm(z):
    return z[0]**2 + z[1]**2


def gcd_norm(x, y):
    """Euclidean division in Z[i]. Exact ties are rounded upwards."""
    while y != (0, 0):
        d = norm(y)
        z = mul(x, (y[0], -y[1]))
        q = tuple((2*c+d)//(2*d) for c in z)
        x, y = y, sub(x, mul(q, y))
        assert 2*norm(y) <= d
    return norm(x)


def quartic(z):
    """N(z + sqrt(2)) for z in Z[i]."""
    return norm(sub(mul(z, z), (2, 0)))


def quadratic_cases():
    denominators = set()
    for p, A, u, v in itertools.product((7, 11, 19, 23), (6, 12, 18, 24, 36),
                                         range(1, 7), range(1, 6)):
        z = (u, v)
        t = scale(p**A, z)
        h = sub(ONE, scale(-432, t))
        b = scale(-1, mul(t, h))
        assert b not in denominators
        denominators.add(b)
        B, C = norm(z), norm(h)
        assert p % 4 == 3 and (B*C) % p and gcd_norm(z, h) == 1
        assert norm(b) == p**(2*A)*B*C
        # A deliberately nonprimitive presentation touching selected and other primes.
        common = scale(p, mul((1, 1), z))
        den = mul(common, b)
        numer = {}
        for n in sorted(set().union(*BASE)):
            x = sub(ONE, scale(n, b))
            y = sub(common, scale(n, den))
            g = gcd_norm(y, den)
            assert g == norm(common) == 2*p*p*B
            assert norm(y) == g*norm(x) and norm(den) == g*norm(b)
            assert gcd_norm(x, b) == 1
            numer[n] = norm(y)//g
            assert numer[n]*max(Q(norm(b), numer[n]), 1) == max(norm(b), numer[n])
        yield (p, A, u, v), B, C, norm(b), numer


def quartic_cases():
    values = set()
    for p, A, u, v, a in itertools.product((3, 7, 11), (1, 2, 4), (1, 2), (1, 2, 3),
                                            range(1, 13)):
        x = (a, 1)
        if math.gcd(quartic(x), 5*p) != 1:
            continue
        r, s = power((2, 1), u), power((2, -1), v)
        b = scale(p**A, mul(r, s))
        assert (b, a) not in values
        values.add((b, a))
        B, C = norm(r)**2, norm(s)**2
        assert gcd_norm(r, s) == 1 and math.gcd(B, C) > 1
        assert norm(b)**2 == p**(4*A)*B*C
        numer = {n: quartic(sub(x, scale(n, b))) for n in sorted(set().union(*EXT))}
        yield (p, A, u, v, a), B, C, norm(b)**2, numer


def truncate(m, bits):
    if bits == 0:
        return 0
    if bits is None:
        return m
    off = max(0, m.bit_length()-bits)
    lo = (m >> off) << off
    assert lo <= m and (m-lo)*(1+2**(bits-1)) < m
    return lo


def upper(positive, lower_negative, captured):
    """Only inputs allowed to the estimator. No selected norm or missing mask."""
    return (sum(Q(x, d) for x, d in positive)
            - sum(Q(x, d) for x, d in lower_negative)) / captured


def audit(cases, grids, degree):
    legacy, rows = Counter(), []
    counts = defaultdict(Counter)
    seen = set()
    for params, B, C, den, numer in cases:
        assert params not in seen
        seen.add(params)
        p, A = params[:2]
        target, M = p**(degree*A), B*C
        assert all(x > 0 for x in numer.values()) and min(B, C) > 1
        assert all(Q(x, M)*Q(den, x) == target for x in numer.values())
        masks = dict(empty=1, B=B, C=C, BC=M)
        old_grids = []
        for T in grids:
            assert len(set(T)) == len(T) == degree+1
            D = [math.prod(i-j for j in T if j != i) for i in T]
            pos = [(numer[n], d) for n, d in zip(T, D) if d > 0]
            neg = [(numer[n], -d) for n, d in zip(T, D) if d < 0]
            signed = sum(Q(numer[n], d*M) for n, d in zip(T, D))
            assert signed == target
            drop = upper(pos, [], M)
            absolute = sum(Q(numer[n], abs(d)*M) for n, d in zip(T, D))
            assert target < drop < absolute and absolute == 2*drop-target
            stat = counts[str(T)]
            stat["cases"] += 1
            stat["absolute"] += int(absolute <= 2*target)
            for bits, method in ((0, "drop"), (1, "bit1"), (4, "bit4"), (5, "bit5"), (None, "exact")):
                lower = [(truncate(x, bits), d) for x, d in neg]
                bounds = {k: upper(pos, lower, L) for k, L in masks.items()}
                error = sum(Q(x-r, d) for (x, d), (r, _) in zip(neg, lower))
                for k, val in bounds.items():
                    assert val*masks[k] == target*M + error
                    assert val >= target and val*masks[k] == bounds["BC"]*M
                    stat[k+"_"+method] += int(val <= 2*target)
                    if bits != 0:
                        assert val <= prev[k]
                    if bits is None:
                        assert val*masks[k] == target*M
                if bits in (1, 4, 5):
                    assert (bounds["BC"]-target)*(1+2**(bits-1)) < drop-target
                prev = bounds
            # Negative controls, never counted as valid estimates.
            assert upper(pos, neg, M*B) < target           # overlapping masks
            assert drop - sum(Q(x, d) for x, d in neg) < target  # wrong side of interval
            if degree == 2:
                for name, val in (("absolute", absolute), ("drop", drop),
                                  ("positive_only", drop*M)):
                    legacy[str(T)+" "+name] += int(val <= 2*target)
                old_grids.append(dict(T=T, relative_upper=str(drop/target),
                                      both=str(absolute/target)))
        if degree == 2:
            _, _, u, v = params
            rows.append(dict(p=p, A=A, u=u, v=v, outside_norm=str(M),
                             selected_norm=str(target), grids=old_grids))
    result = dict(inputs=len(seen), grids=dict(counts))
    if degree == 2:
        # Byte-level regression on the previous data format. No file is read.
        old = dict(curves=len(rows), within_factor_two=legacy, rows=rows)
        raw = (json.dumps(old, indent=1)+"\n").encode()
        digest = hashlib.sha256(raw).hexdigest()
        assert len(seen) == 600 and digest == OLD_SHA
        result["recreated_curves_json_sha256"] = digest
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with capture.json")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE.")
    data = dict(quadratic=audit(quadratic_cases(), BASE, 2),
                quartic=audit(quartic_cases(), EXT, 4))
    text = json.dumps(data, sort_keys=True, indent=2)+"\n"
    if args.check:
        if text.encode() != Path(__file__).with_suffix(".json").read_bytes():
            raise SystemExit("capture.json mismatch")
        print("capture.json OK")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
