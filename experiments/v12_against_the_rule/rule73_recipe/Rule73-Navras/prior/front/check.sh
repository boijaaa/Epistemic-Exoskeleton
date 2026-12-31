#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++17 trace.cpp -o "$work/trace"
"$work/trace" "$work/head.bin"
python3 -B front.py "$work/head.bin" | diff -u front.txt -
python3 -B lift.py "$work/head.bin" | diff -u lift.txt -
