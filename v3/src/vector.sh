#!/bin/sh
# On ARM with SHA3 instructions this exercises the two-lane Keccak backend.
# Use the original byte batches. The two variants alternate at every sample.
set -eu
cd "$(dirname "$0")/.."
mkdir -p work
case $(uname -m) in
    arm64|aarch64) cpu=-mcpu=native ;;
    *) cpu=-march=native ;;
esac
compiler=${CXX:-c++}
"$compiler" -std=c++17 -O3 "$cpu" -DNDEBUG -pthread native/paired.cpp -o work/paired
printf '1 77 0 68\n' >work/pair-shortlist
work/paired result/distinct 1 1 work/pair-shortlist >work/vector-check.csv
work/paired result/test-a 12 10 result/test-a/order >work/verification.csv
mv work/verification.csv result/verification.csv
python3 src/vector.py
