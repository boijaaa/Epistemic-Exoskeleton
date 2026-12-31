#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-6}"
for s in upper_wall cross_proof outbound_recipe outbound_bridge mirror; do
  python3 -B "$s.py" | diff -u "$s.txt" -
done
python3 -B realize.py | diff -u first.csv -
if [[ "${FULL:-0}" == 1 && -z "${TRACE:-}" ]]; then
  g++ -O3 -std=c++17 -march=native -fopenmp run.cpp -o "$tmp/run"
  TRACE="$tmp/rings.bin"
  "$tmp/run" 80000000 "$TRACE"
fi
if [[ -n "${TRACE:-}" ]]; then
  TRACE=$(realpath "$TRACE")
  echo "c50cfae2084001a726ecdd261ebdc7e7229fb8846e8492612cdfed77f325a4e0  $TRACE" | sha256sum -c -
  for s in upper_bounds outbound_audit turn; do
    g++ -O3 -std=c++17 "$s.cpp" -o "$tmp/$s"
    "$tmp/$s" "$TRACE" | diff -u "$s.txt" -
  done
  if [[ "${FULL:-0}" == 1 ]]; then
    g++ -O3 -std=c++17 -march=native -fopenmp binary.cpp -o "$tmp/binary"
    "$tmp/binary" 16287400 "$TRACE" | diff -u binary.txt -
  fi
fi
echo "All selected checks passed."
