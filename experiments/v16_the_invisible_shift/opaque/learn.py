#!/usr/bin/env python3
"""Infer a common reduced denominator using only the labelled JSON records."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import prod
from pathlib import Path


def predict(rows):
    """Apply the fitted rule to a nonempty sequence of rational rows."""
    if not rows:
        raise ValueError("expected at least one row")
    key = None
    for row in rows:
        q = (2 * Fraction(row[2]) * Fraction(row[4])).denominator
        if key is None:
            key = q
        elif q != key:
            return 0
    return 1


def fit(records):
    data = [([[Fraction(v) for v in row] for row in r["x"]], r["y"])
            for r in records]
    width = len(data[0][0][0])
    scores = {}
    for size in (1, 2):
        for columns in combinations(range(width), size):
            for scale in (1, 2):
                def classify(rows):
                    values = (scale * prod(row[j] for j in columns) for row in rows)
                    return int(len({v.denominator for v in values}) == 1)
                scores[columns, scale] = sum(classify(x) == y for x, y in data)
    return scores


if __name__ == "__main__":
    records = json.loads(Path(__file__).with_name("train.json").read_text())
    scores = fit(records)
    best = max(scores.values())
    winners = [(tuple(j + 1 for j in cols), scale) for (cols, scale), score
               in scores.items() if score == best]
    print("Candidates:", len(scores), "winning (columns 1-based, scale):", winners)
    print("Training hits:", best, "/", len(records))
    print("Observed (class, prediction):",
          Counter((r["y"], predict(r["x"])) for r in records))
    print("Row key counts:", Counter((2 * Fraction(c) * Fraction(e)).denominator
                                     for r in records for _, _, c, _, e in r["x"]))
    print("Prefix cap, training errors")
    for n in range(1, 1 + max(len(r["x"]) for r in records)):
        print(n, sum(predict(r["x"][:n]) != r["y"] for r in records))
