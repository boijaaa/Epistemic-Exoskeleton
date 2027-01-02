#!/usr/bin/env bash
set -eu -o pipefail
cd "$(dirname "$0")"
D="$(mktemp -d)"
trap 'rm -rf -- "$D"' EXIT
for f in main10 test10 defects six10 splitfull split6 extend6 union check12 walk12 number; do
  g++ -std=c++17 -O3 -march=native "$f.cpp" -o "$D/$f"
done
"$D/main10" <start10.txt >"$D/heavy10.txt" 2>"$D/main10.log"
"$D/test10" <"$D/heavy10.txt" >"$D/solutions10.txt" 2>"$D/test10.log"
"$D/defects" <"$D/heavy10.txt" >"$D/classes10.txt" 2>"$D/defects.log"
"$D/six10" <"$D/heavy10.txt" >"$D/six10.txt" 2>"$D/six10.log"
"$D/splitfull" <"$D/heavy10.txt" >"$D/seven.txt" 2>"$D/splitfull.log"
test ! -s "$D/seven.txt"
for j in 0 1; do
  "$D/split6" 2 "$j" <"$D/six10.txt" >"$D/six12$j.txt" 2>"$D/six12$j.log"
done
cat "$D/six120.txt" "$D/six121.txt" >"$D/split6s.txt"
for j in 0 1; do
  "$D/extend6" 2 "$j" <"$D/split6s.txt" >"$D/e$j.txt" 2>"$D/ext$j.log"
done
cat "$D/e0.txt" "$D/e1.txt" | "$D/union" >"$D/heavy12.txt" 2>"$D/extend6.log"
"$D/check12" <"$D/heavy12.txt" >"$D/check12.log"
"$D/walk12" <"$D/heavy12.txt" >"$D/walk12.txt" 2>"$D/walk12.log"
"$D/check12" <"$D/walk12.txt" >"$D/walkcheck.log"
"$D/number" <"$D/defects.log" >"$D/number.log"
cp examples.py "$D/"
(cd "$D"; python3 -B examples.py >examples.csv)
cp ambiguity.py "$D/"
(cd "$D"; python3 -B ambiguity.py)
cp summary.py "$D/"
(cd "$D"; python3 -B summary.py)
cmp "$D/number.log" number.log
cmp "$D/examples.csv" examples.csv
