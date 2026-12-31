#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
(
cd projection
python3 -B atlas.py "$d" | diff -u results.txt -
for c in hidden even odd; do diff -u "$c.csv" "$d/$c.csv"; done
echo 'Projection and 4x3 carry OK'
)
(
cd width
python3 -B verify.py | diff -u results.txt -
echo 'Width OK'
)
(
cd blocks
python3 -B check.py | diff -u cases.txt -
g++ -std=c++17 -O3 replay.cpp -o "$d/replay"
"$d/replay" | python3 -B two.py | diff -u n2.txt -
echo 'Blocks OK'
)
(
cd wall
python3 -B phase.py | diff -u phase.txt -
python3 -B short.py
g++ -std=c++17 -O3 -D_GLIBCXX_ASSERTIONS trace.cpp -o "$d/trace"
"$d/trace" < words.txt | diff -u trace.txt -
echo 'Wall OK'
)
