#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
for stem in pairs zero single double aonly; do
  g++ -std=c++17 -O3 -march=native "$stem.cpp" -o "$tmp/$stem"
done
cp orbit.py orbits.txt verify.py "$tmp/"
cd "$tmp"
./pairs >pairs.log
./single 0 0 1 >sg0.log
./double 0 1 >all.log
head -26 all.log >db0.log
for ((i=0;i<7;i++)); do
  ./aonly "$i" 7 >"aa$i.log"
  ./zero 1 "$i" 7 >"z$i.log"
done
python3 -B verify.py
