#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-6}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++17 local.cpp -o "$work/local"
"$work/local" | diff -u local.txt -
g++ -O3 -std=c++17 replay.cpp -o "$work/replay"
g++ -O3 -std=c++17 -march=native -fopenmp run.cpp -o "$work/run"
"$work/run" 500000 "$work/short.bin" 2>"$work/short.log"
echo "a0bc745f98e6b82adfe6f47f11378a04f143989e1f66298472ed389369594978  $work/short.bin" | sha256sum -c -
"$work/replay" "$work/short.bin" | diff -u short.txt -
(cd seven; python3 -B seven.py | diff -u seven.txt -)
(cd codec; python3 -B proof.py | diff -u proof.txt -)
(cd wall; for f in bridge gaps triple; do python3 -B "$f.py" | diff -u "$f.txt" -; done)
(cd speed; g++ -O3 -std=c++17 -D_GLIBCXX_ASSERTIONS inner.cpp -o "$work/inner"; "$work/inner" | diff -u results.csv -)
args=()
if [[ -n "${TRACE:-}" || "${LONG:-0}" == 1 ]]; then
    if [[ -z "${TRACE:-}" ]]; then
        TRACE="$work/big.bin"
        "$work/run" 80000000 "$TRACE"
    fi
    echo "c50cfae2084001a726ecdd261ebdc7e7229fb8846e8492612cdfed77f325a4e0  $TRACE" | sha256sum -c -
    [[ $(head -c 448000016 "$TRACE" | sha256sum | cut -d' ' -f1) == 17bd062d71caed6eef367de2d3645b84f6b9ff126080ff6a13d74a46d9050ed5 ]]
    "$work/run" 15757950 "$work/direct.bin" direct 2>"$work/direct.log"
    echo "604e236c5ce59be95a7b2ecddde86c8e0c80af42b6a20d0cfd9a6013085e8790  $work/direct.bin" | sha256sum -c -
    cmp -n 126063616 "$work/direct.bin" "$TRACE"
    "$work/replay" "$TRACE" | diff -u long.txt -
    args+=("$TRACE")
fi
python3 -B certificate.py "${args[@]}" | diff -u certificate.txt -
python3 -B splice.py "${args[@]}" | diff -u splice.txt -
echo 'All selected checks passed.'

