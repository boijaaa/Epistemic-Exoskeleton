#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
compile(){ g++ -O3 -std=c++17 -march=native -D_GLIBCXX_ASSERTIONS "$@"; }
(
 cd core
 python3 projection.py | diff -u projection.txt -
 python3 past4.py | diff -u past4.txt -
 for t in local trajectory snapshot; do
  compile "$t.cpp" -o "$d/$t"
  out="$t"; if [[ "$t" == "snapshot" ]]; then out=rows; fi
  "$d/$t" | diff -u "$out.txt" -
 done
 echo "Core checks passed through 500000"
 if [[ "${LONG:-0}" == 1 ]]; then
  compile -DLONG_RUN trajectory.cpp -o "$d/long"
  "$d/long" | diff -u long.txt -
  echo "Long check passed through 8000000"
 fi
)
(cd past; python3 past5.py | diff -u past5.txt -)
(cd diagonal; python3 stairs.py | diff -u stairs.txt -)
echo "Precursor and diagonal checks passed"
if [[ "${EXTRA:-0}" == 1 ]]; then
 (cd edge; compile gate.cpp -o "$d/gate"; "$d/gate" | diff -u gate2.txt -; python3 summarize.py | diff -u summary.txt -)
 (cd wall; python3 triple.py | diff -u triple.txt -; compile bits.cpp -o "$d/bits"; python3 bits.py | "$d/bits" | diff -u bits.txt -)
 echo "Wall checks passed"
fi
