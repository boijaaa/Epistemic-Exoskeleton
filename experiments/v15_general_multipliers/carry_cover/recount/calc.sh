#!/bin/bash
set -eu
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
g++ -O3 -march=native -std=c++17 enumerate.cpp -o "$tmp/rows"
N=${1:-1}
cat ../closure/baseline.txt ../closure/new.txt > "$tmp/all.txt"
pids=()
for ((i=0;i<N;i++));do
 "$tmp/rows" $((4571*i/N+1)) $((4571*(i+1)/N)) < "$tmp/all.txt" > "$tmp/$i" &
 pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid"; done
for ((i=0;i<N;i++));do cat "$tmp/$i";done
