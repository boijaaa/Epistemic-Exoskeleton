#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++17 local.cpp -o "$tmp/local"
"$tmp/local" | diff -u local.txt -
g++ -O3 -std=c++17 previous/shanti_local.cpp -o "$tmp/shanti_local"
"$tmp/shanti_local" | diff -u previous/shanti_local.txt -
python3 -B threshold.py | diff -u threshold.txt -
python3 -B responses.py | diff -u responses.txt -
(cd incoming; for f in predecessor actual; do python3 -B "$f.py" | diff -u "$f.txt" -; done)
(cd front; bash check.sh)
(cd renewal; python3 -B rapid.py | diff -u rapid.txt -)
g++ -O3 -std=c++17 relay.cpp -o "$tmp/relay"
if [[ -n "${TRACE:-}" || "${LONG:-0}" == 1 ]]; then
  if [[ -z "${TRACE:-}" ]]; then
    g++ -std=c++17 -O3 -fopenmp -march=native run.cpp -o "$tmp/run"
    TRACE="$tmp/big.bin"
    OMP_NUM_THREADS="${OMP_NUM_THREADS:-6}" "$tmp/run" 80000000 "$TRACE"
  fi
  TRACE=$(realpath "$TRACE")
  echo "c50cfae2084001a726ecdd261ebdc7e7229fb8846e8492612cdfed77f325a4e0  $TRACE" | sha256sum -c -
  "$tmp/relay" "$TRACE" | diff -u results.txt -
  python3 -B examples.py "$TRACE" | diff -u examples.txt -
  python3 -B incoming/trace13.py "$TRACE" | diff -u incoming/trace13.txt -
  python3 -B renewal/mirror.py "$TRACE" | diff -u renewal/mirror.txt -
else
  head -n -1 renewal/mirror.txt > "$tmp/expected.txt"
  python3 -B renewal/mirror.py | diff -u "$tmp/expected.txt" -
fi
echo 'All selected tests passed.'

