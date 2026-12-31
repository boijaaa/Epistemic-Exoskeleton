#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -std=c++17 -O3 shanti_local.cpp -o "$work/local"
"$work/local" | diff -u local.txt -
if [[ -n "${TRACE:-}" || "${LONG:-0}" == 1 ]]; then
  if [[ -n "${TRACE:-}" ]]; then
    ln -s "$(realpath "$TRACE")" "$work/big.bin"
  else
    g++ -std=c++17 -O3 -march=native -fopenmp run.cpp -o "$work/run"
    OMP_NUM_THREADS="${OMP_NUM_THREADS:-6}" "$work/run" 80000000 "$work/big.bin"
  fi
  echo "c50cfae2084001a726ecdd261ebdc7e7229fb8846e8492612cdfed77f325a4e0  $work/big.bin" | sha256sum -c -
  g++ -O3 -std=c++17 shanti_tr.cpp -o "$work/verify"
  (cd "$work"; ./verify) | diff -u trace.txt -
fi
echo OK
