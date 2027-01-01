#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base="$PWD"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp *.cpp *.py *.txt *.bin *.out "$tmp/"
cd "$tmp"
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
python3 Rule73-Cycle.py
python3 dwell.py >results.txt
python3 summarize.py >summary.txt
for f in results.txt cycles.csv signs.csv transitions.csv forks.csv summary.txt periods.csv; do cmp "$f" "$base/$f"; done
python3 stay_extended.py words.bin >stay_extended.log
cmp stay_extended.log "$base/stay_extended.log"
for method in hidden5 direct; do
   g++ -O3 -std=c++17 "$method.cpp" -o "$method"
   "./$method" |cmp - "$base/hidden5.txt"
done
if [[ ${1:-} == full ]]; then
  for method in tails strong; do
    g++ -O3 -std=c++17 -fopenmp "$method.cpp" -o "$method"
  done
  for k in 1 2 3 4 5 6; do
    ./tails 12000 160 "$k" > "r$k.txt"
    cmp "r$k.txt" "$base/r$k.txt"
  done
  awk '$2<0{print $1}' r1.txt r3.txt > focus
  awk '$2<0{print $1}' r2.txt r6.txt > focus2
  ./tails 750000 240 0 < focus > focus.out
  ./strong 600000 960 0 < focus > deeper.out
  ./strong 50000 250 0 < focus2 > deeper2.out
  python3 flag.py | ./tails 12000 200 0 > base51.out
  awk '$2<0{print $1}' base51.out | ./strong 60000 260 0 >end51.out
  for f in focus.out deeper.out deeper2.out base51.out end51.out; do cmp "$f" "$base/$f"; done
  python3 summarize.py
fi
echo "All requested checks passed."
