#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
(
cd carry
for f in base real cells; do
  g++ -std=c++17 -O3 "$f.cpp" -o "$d/$f"
  "$d/$f" | diff -u "$f.txt" -
done
python3 -B identify.py | diff -u results.txt -
python3 -B merge.py | diff -u merge.txt -
)
(cd next_bit && python3 -B check.py | diff -u edges.csv -)
(cd wall && python3 -B phase.py | diff -u phase.txt -)
(cd annulus && python3 -B verify.py)
echo 'Main checks passed.'
