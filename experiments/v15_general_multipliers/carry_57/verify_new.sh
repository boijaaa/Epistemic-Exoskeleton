#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D="$(mktemp -d)"
trap 'rm -rf -- "$D"' EXIT
g++ -std=c++17 -O3 lift/compare.cpp -o "$D/compare"
g++ -std=c++17 -O3 lift/check12.cpp -o "$D/check12"
cat twelve/extra.txt twelve/local/sample.txt lift/walk12.txt | "$D/compare" > "$D/nine.txt"
cmp "$D/nine.txt" lift/walknew.txt
"$D/check12" < "$D/nine.txt" > "$D/nine.log"
python3 - "$D/nine.log" <<'PY'
import sys
from pathlib import Path
def read(path):
    return [line.split()[:-2] for line in Path(path).read_text().splitlines()]
data=read(sys.argv[1])
assert data==read("lift/new9.log")
assert len(data)==9 and sum(int(x[4]) for x in data)==31
assert all(0<int(x[6])<4095 and 0<int(x[8])<4095 for x in data)
print("PASS: 9 new systems, 31 extensions, all covered.")
PY
