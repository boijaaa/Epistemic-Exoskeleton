#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-6}"
python3 -B proof.py | diff -u proof.txt -
python3 -B verify.py | diff -u verify.txt -
g++ -O3 -std=c++17 rings.cpp -o "$tmp/rings"
"$tmp/rings" | diff -u <(head -6 rings.txt) -
if [[ "${FULL:-0}" == 1 ]]; then
    "$tmp/rings" 5 | diff -u rings.txt -
    g++ -O3 -std=c++17 -march=native -fopenmp-simd raw.cpp -o "$tmp/raw"
    "$tmp/raw" | diff -u raw.txt -
    "$tmp/raw" 9709787 1449217 | diff -u raw2.txt -
    g++ -O3 -std=c++17 -march=native -fopenmp space.cpp -o "$tmp/space"
    "$tmp/space" 10000000 | diff -u space.txt -
    if [[ -z "${TRACE:-}" ]]; then
        g++ -O3 -std=c++17 -march=native -fopenmp run.cpp -o "$tmp/run"
        TRACE="$tmp/rings.bin"
        "$tmp/run" 80000000 "$TRACE"
    fi
fi
if [[ -n "${TRACE:-}" ]]; then
    export TRACE=$(realpath "$TRACE")
    echo "c50cfae2084001a726ecdd261ebdc7e7229fb8846e8492612cdfed77f325a4e0  $TRACE" | sha256sum -c -
    g++ -std=c++17 -O3 audit.cpp -o "$tmp/audit"
    "$tmp/audit" "$TRACE" | diff -u audit.txt -
fi
bash prior/check.sh
echo "All requested checks passed."
