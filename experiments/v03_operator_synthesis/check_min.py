"""Audit trials.csv independently. Run with Python 3.12, no packages or network.

Input IDs name eight-bit assignments. Base formulas have at least one variable
and unrestricted AND/OR gates. Extension cost counts rows in one new operator's
truth table. This checker never calls the learner and does not read its targets.
The 256-point accuracy flag is checked for valid format only. Checking it would
require the final expression and the unobserved task definition.

The separate two-variable calculation compares minimal numbers of gates, not
table cost. Formula trees pay for repeated subexpressions. Circuits may share
all previous outputs. Every AND, OR and extra gate costs one. No free constant,
inversion or complement wire is supplied. Each run has only one extra gate type.
"""
import argparse
import csv
import json
from collections import Counter, deque
from functools import lru_cache
from itertools import product
from pathlib import Path

FIELDS = "seed prefix task train_ids labels table status exact256".split()
UNIVERSE = tuple(frozenset(i for i in range(8) if x >> i & 1) for x in range(256))


def minimum_extension(observed):
    """Return the unique cheapest extra gate table and a certificate.

    A variable-only AND/OR expression is monotone and preserves both endpoints.
    Conversely, take the OR of the conjunctions of variables in each positive
    row's support. If there are no positives, use the AND of all eight inputs.
    This matches the observations unless a positive lies below a negative, an
    empty conjunction is needed, or the all-ones input is labeled zero.
    When monotone, the latter two cases need only constant 1 or 0 respectively.
    A decreasing pair rules out ALL constants and monotone unary tables, even
    when substituted anywhere. The remaining unary table 10 suffices via a DNF
    of complete signed input assignments. This is a table-size result for
    unbounded formulas; it implies neither shortest expressions nor test fit.
    """
    positives = [x for x, v in observed.items() if v]
    negatives = [x for x, v in observed.items() if not v]
    for x in positives:
        for y in negatives:
            if UNIVERSE[x] <= UNIVERSE[y]:
                return "10", (x, y)
    if observed.get(0) == 1:
        return "1", (0,)
    if observed.get(255) == 0:
        return "0", (255,)
    return "", ()


def check_row(row):
    ids = [int(x) for x in row["train_ids"].split()]
    labels = row["labels"]
    if not ids or len(ids) != len(labels) or set(labels) - set("01"):
        raise ValueError("invalid training IDs or label count")
    if len(set(ids)) != len(ids) or not all(0 <= x < 256 for x in ids):
        raise ValueError("repeated or out-of-range ID")
    required, certificate = minimum_extension(dict(zip(ids, map(int, labels))))
    status, table = row["status"], row["table"]
    if status not in ("no_failure", "induced", "unresolved"):
        raise ValueError(f"invalid status {status!r}")
    if (status == "no_failure") != (required == ""):
        raise ValueError(f"{status!r} conflicts with required table {required!r}, witness {certificate}")
    expected = required if status == "induced" else ""
    if table != expected:
        raise ValueError(f"expected {expected!r}, got {table!r}, witness {certificate}")
    if row["exact256"] not in ("", "0", "1"):
        raise ValueError("malformed exact256")
    return status, required or "none"


def check_file(path):
    counts = Counter()
    with Path(path).open(encoding="utf-8-sig", newline="") as f:
        reader = csv.DictReader(f)
        missing = set(FIELDS).difference(reader.fieldnames or ())
        if missing:
            raise ValueError(f"{path} missing columns {sorted(missing)}")
        for row in reader:
            try:
                counts[check_row(row)] += 1
            except (ValueError, TypeError) as err:
                key = (row["seed"], row["prefix"], row["task"])
                raise ValueError(f"{path} line {reader.line_num} {key}: {err}") from err
    if not counts:
        raise ValueError(f"{path} has no trials")
    return {"file": Path(path).name, "rows": counts.total(),
            "counts": [{"status": s, "minimum_table": t, "rows": n}
                       for (s, t), n in sorted(counts.items())]}


# Functions are four-bit words for assignments (00,01,10,11), in that order.
X, Y, XOR = 0b0011, 0b0101, 0b0110


@lru_cache(maxsize=None)
def transitions(extra):
    """Enumerate every elementary application including repeated arguments."""
    gates = [("and", "0001"), ("or", "0111")]
    if extra is not None:
        gates.append(("g", extra))
    edges = []
    for name, table in gates:
        n = {1: 0, 2: 1, 4: 2}[len(table)]
        for args in product(range(16), repeat=n):
            out = 0
            for i in (3, 2, 1, 0):
                j = 0
                for arg in args:
                    j = (j << 1) | ((arg >> i) & 1)
                out = (out << 1) | int(table[j])
            edges.append((args, out, name))
    return edges


def tree_minimum(extra):
    """Relax the finite cost equations until no truth table improves."""
    cost = {X: 0, Y: 0}
    expr = {X: "x", Y: "y"}
    while True:
        changed = False
        for args, out, op in transitions(extra):
            if not all(a in cost for a in args):
                continue
            n = 1 + sum(cost[a] for a in args)
            if out not in cost or n < cost[out]:
                cost[out] = n
                expr[out] = op + "(" + ",".join(expr[a] for a in args) + ")"
                changed = True
        if not changed:
            return cost.get(XOR), expr.get(XOR)


def circuit_minimum(extra):
    """Breadth first search over sets of all available two-input functions."""
    start = (1 << X) | (1 << Y)
    seen = {start}
    queue = deque([(start, 0)])
    edges = {(sum(1 << a for a in set(args)), 1 << out)
             for args, out, _ in transitions(extra)}
    while queue:
        state, depth = queue.popleft()
        for need, output in edges:
            if need & state != need or state & output:
                continue
            if output == 1 << XOR:
                return depth + 1
            child = state | output
            if child not in seen:
                seen.add(child)
                queue.append((child, depth + 1))
    return None


def compare_gates():
    results = []
    tables = [None] + [format(j, f"0{n}b") for n in (1, 2, 4) for j in range(1 << n)]
    for table in tables:
        size, formula = tree_minimum(table)
        circuit = circuit_minimum(table)
        if (size is None) != (circuit is None) or (size is not None and circuit > size):
            raise ValueError(f"tree/circuit contradiction for {table!r}")
        results.append(dict(extra=table, table_bits=len(table or ""), tree_gates=size,
                            circuit_gates=circuit, example_tree=formula))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", nargs="*", help="trials CSVs; omit for gate comparison only")
    args = parser.parse_args()
    report = {"audits": [check_file(p) for p in args.csv],
              "two_input_xor": compare_gates()}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
