#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
(
cd local
g++ -std=c++17 -O3 center.cpp -o "$d/center"
"$d/center" | diff -u center.txt -
python3 -B center.py | diff -u center-results.txt -
python3 -B laws.py
g++ -std=c++17 -O3 phases.cpp -o "$d/phases"
"$d/phases"
)
(
cd heights
python3 -B check.py
python3 -B jumps.py
)
(
cd moving
g++ -O3 -std=c++17 verify.cpp -o "$d/move"
"$d/move" | diff -u result.csv -
python3 -B witness.py
)
echo 'Extras verified.'
