#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-6}
g++ -O3 -march=native -fopenmp -std=c++17 wall.cpp -o "$d/wall"
g++ -O3 -march=native -std=c++17 gen.cpp -o "$d/gen"
for m in 6 12 18 24;do
  "$d/gen" "$m" > "$d/periodic"
  "$d/wall" "$m" "$((m+4))" < "$d/periodic" | tee -a "$d/result"
done
diff -u results.csv "$d/result"
