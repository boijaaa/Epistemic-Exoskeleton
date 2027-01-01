#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
# Run in a temporary copy so that the input tables stay unchanged.
cd "$(dirname "$0")"
base="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp *.py *.cpp *.txt *.bin *.in *.out "$tmp/"
cd "$tmp"
python3 structure.py
python3 bridge.py
python3 independent.py > independent.txt
python3 inherit.py > inherit.txt
python3 schedule.py > schedule.txt
python3 memory.py > memory.txt
python3 periodic.py > periodic.txt
python3 signature.py > signature.txt
for f in independent.txt matches.csv inherit.txt schedule.txt relay.csv memory.txt periodic.txt signature.txt; do cmp "$f" "$base/$f"; done
python3 audit72.py .
g++ -O3 -std=c++17 suffix.cpp -o suffix
./suffix 5500000 > maxima.txt
cmp maxima.txt "$base/maxima.txt"
if [[ ${1:-} == full || ${1:-} == extra ]]; then
   g++ -O3 -march=native -std=c++17 -fopenmp lifts.cpp -o lifts
   g++ -O3 -march=native -std=c++17 -fopenmp sparse.cpp -o sparse
   python3 classes.py 72 >72.in
   cmp 72.in "$base/72.in"
   ./lifts 200000 12000 <72.in >72.out
   cmp 72.out "$base/72.out"
   awk '$2<0{print $1}' 72.out > hard72
   ./lifts 1600000 6000 <hard72 >hard72.out
   cmp hard72.out "$base/hard72.out"
   ./sparse 1900000 5000 <hard72 >fast.out 2>fast.log
   cmp fast.out "$base/fast.out"
   head -c36 hard72|./sparse 600000 5000 >word36.out 2>word36.log
   cmp word36.out "$base/word36.out"
   head -c36 hard72|./lifts 600000 5000 |cmp - "$base/word36.out"
   if [[ $1 == extra ]]; then
      for q in 76 80 84 88; do
         python3 classes.py "$q" | ./lifts 200000 12000 > "$q.out"
         cmp "$q.out" "$base/$q.out"
      done
      awk '$2<0{print $1}' 76.out 80.out 84.out 88.out|./sparse 750000 2000 >extra.out 2>extra.log
      cmp extra.out "$base/extra.out"
      python3 other.py
   fi
fi
echo 'All requested checks passed.'
