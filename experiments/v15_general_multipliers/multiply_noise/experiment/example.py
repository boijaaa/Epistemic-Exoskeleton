"""Construct an optimal example for b=2, m=3 and k>=1. Python 3."""
import argparse

X = "1010"
Y = "10000110110111011000"
A2, B2 = "101011010101111110100000001010", ""
A3, B3 = "101010111101000", "010000001011010110101111100"
W19 = "1010001110001111010"


def example(k):
    if k < 1:
        raise ValueError("k must be positive")
    if k == 1:
        return W19
    if k % 2 == 0:
        n, a, b = (k - 2) // 2, A2, B2
    else:
        n, a, b = (k - 3) // 2, A3, B3
    return X*n + a + Y*n + b


def multiply(word):
    carry, visits, bits = 0, [0]*6, []
    for x in map(int, word):
        visits[2*carry + x] += 1
        carry, bit = divmod(3*x + carry, 2)
        bits.append(str(bit))
    return "".join(bits), carry, visits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, help="number of permitted substitutions")
    args = parser.parse_args()
    if args.k < 1:
        parser.error("k must be positive")
    w = example(args.k)
    y, carry, counts = multiply(w)
    print("k", args.k, "length", len(w))
    print("input  (LSB first)", w)
    print("output (LSB first)", y)
    print("input  (MSB first)", w[::-1])
    print("output (MSB first)", y[::-1])
    print("visits", *counts)
    print("unobserved carry", carry)
