#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
temp="$(mktemp -d)"
trap 'rm -rf -- "$temp"' EXIT
g++ -std=c++17 -O3 -march=native closure.cpp -o "$temp/closure"
g++ -std=c++17 -O3 -march=native test.cpp -o "$temp/test"
"$temp/closure" <baseline.txt >"$temp/new.txt" 2>"$temp/closure.log"
tail -1 "$temp/closure.log" | cmp - closure_status.log
cmp new.txt "$temp/new.txt"
"$temp/test" <"$temp/new.txt" >"$temp/test.log"
cmp test.log "$temp/test.log"
python3 -B verify.py
