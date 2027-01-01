#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
verify_log() { file="$1"; shift; "$@" | diff -u "$file" -; }
verify_log results.txt python3 audit.py
verify_log certified.txt python3 certify.py windows.txt
verify_log checks.log python3 checks.py
python3 seams.py
verify_log record.log python3 record.py
python3 verify_counts.py
verify_log five.log python3 five.py
verify_log merger.log python3 merger.py
python3 matching.py
verify_log preimage.log python3 preimage.py
verify_log dpcheck.log python3 dpcheck.py
verify_log extensions.log python3 extensions.py
if [[ "${1:-}" == "short" ]]; then exit; fi
python3 active.py
python3 holdout.py
verify_log splice.log python3 splice.py
g++ -O3 -std=c++17 all.cpp -o all
verify_log all.log ./all
if [[ "${1:-}" != "full" ]]; then exit; fi
g++ -O3 -std=c++17 -march=native -fopenmp seed.cpp -o seed
OMP_NUM_THREADS="${OMP_NUM_THREADS:-8}" ./seed 5501750
echo "5f687a7ddedb778c0e476493c65a809e68167d5e385acc5b5702fff2572e8caf  wall512.bin" | sha256sum -c -
python3 validate.py
verify_log results.txt python3 audit.py generate
python3 seams.py generate
verify_log record.log python3 record.py generate
g++ -O3 -march=native -std=c++17 ladder.cpp -o ladder
./ladder
python3 matching.py generate
g++ -O3 -march=native -std=c++17 suffix.cpp -o suffix
verify_log suffix.log ./suffix
for name in aligned obstruction; do
 g++ -O3 -march=native -std=c++17 "$name.cpp" -o "$name"
 verify_log "$name.log" "./$name"
done
verify_log verify_counts.log python3 verify_counts.py
