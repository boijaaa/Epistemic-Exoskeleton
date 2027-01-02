"""Check the C++ enumeration and Python example constants against the Lean source."""
import re
from pathlib import Path
from example import example, multiply, X, Y, A2, B2, A3, B3, W19

here = Path(__file__).resolve().parent
root = here.parent
for j, a, b in [(2, A2, B2), (3, A3, B3)]:
    src = (root / f"Seed{j}.lean").read_text()
    for prefix, expected in zip("XAYB", [X, a, Y, b]):
        actual = re.search(rf"def {prefix}{j} : W := \[([01,]*)\]", src)[1].replace(",", "")
        assert actual == expected, (j, prefix, actual, expected)
assert W19 == re.search(r"def w19 : W := \[([01,]+)\]", (root / "Nineteen.lean").read_text())[1].replace(",", "")
listing = (root / "Winners.lean").read_text()
winners = [entry.replace(",", "") for entry in re.findall(r"\[([01,]+)\]", listing)]
assert len(set(winners)) == len(winners) == 19
found = {(1, 18): [], (1, 19): [], (2, 30): []}
totals = {}
for line in (here / "search.txt").read_text().splitlines():
    tag, k, n, *rest = line.split()
    key = int(k), int(n)
    if tag == "total":
        totals[key] = tuple(map(int, rest))
        continue
    assert tag == "word"
    x, y, carry, *counts = rest
    assert len(x) == key[1]
    assert multiply(x) == (y, int(carry), list(map(int, counts)))
    found[key].append(x)
assert totals == {(1, 18): (2000, 0), (1, 19): (10500, 19), (2, 30): (4000752, 530)}
for key, words in found.items():
    assert len(set(words)) == len(words) == totals[key][1]
assert found[1, 19] == winners
assert example(1) in winners and example(2) in found[2, 30]
for k in [*range(1, 101), 1000]:
    x = example(k)
    y, carry, counts = multiply(x)
    assert len(x) == 6*(2*k+1) + (k==1)
    assert 3 * int(x[::-1], 2) == int(y[::-1], 2) + (carry << len(x))
    assert counts == ([3,4,3,3,3,3] if k==1 else [2*k+1]*6)
print("OK. Source constants, search results, carry traces and 101 example lengths agree.")
