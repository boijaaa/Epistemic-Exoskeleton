#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
base="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp *.py *.cpp forks.csv words.bin cuts.txt "$tmp"/
cp -r proofs "$tmp"/
cd "$tmp"
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'assert __debug__ or 1/0'
{
  python3 Rule73-Cycle.py
  python3 gates.py words.bin
  python3 first.py words.bin
  python3 relaycheck.py words.bin
  python3 review.py words.bin
  python3 seam.py
  g++ -O3 -std=c++17 finite_powers.cpp -o powers
  ./powers
  python3 overlap.py
  (cd proofs; python3 all.py check; python3 init.py)
} >verify.txt
for f in verify.txt generations.csv depths.csv paths.csv matches.csv splits.csv;do cmp "$base/$f" "$f";done
python3 bridge.py >bridge.txt
cmp "$base/bridge.csv" bridge.csv
echo "Recorded trajectory, schedules, switches, splices and finite powers checked."
if [ "${1-}" = "proof" ] || [ "${1-}" = "all" ];then
 (
 cd proofs
 g++ -O3 -std=c++17 sparse.cpp -o lag
 python3 all.py input >all.in
 ./lag 200000 2700 <all.in >all.out 2>lag.log
 python3 all.py hard >all-hard.in
 ./lag 3600000 2700 <all-hard.in >all-hard.out 2>hard.log
 cmp "$base/proofs/all.out" all.out
 cmp "$base/proofs/all-hard.out" all-hard.out
 python3 all.py check
 )
fi
if [ "${1-}" = "seed" ] || [ "${1-}" = "all" ];then
 g++ -O3 -march=native -std=c++17 -fopenmp clock.cpp -o clock
 OMP_NUM_THREADS="${OMP_NUM_THREADS:-6}" ./clock "$(wc -c <words.bin)"
 g++ -O3 -std=c++17 -march=native scan.cpp -o scan
 ./scan
 python3 capture.py wall64.bin wall.bin
 python3 seam.py wall64.bin
fi
echo "All requested checks passed."
