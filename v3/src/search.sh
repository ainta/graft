#!/bin/sh
# Optional terminal-guard screening only. Use a fresh package extraction.
# Candidate ranking is approximate. The frozen profiles and Lean build are separate.
set -eu
cd "$(dirname "$0")/.."
mkdir -p work
export OPENBLAS_NUM_THREADS=1
compiler=${CXX:-c++}
for k in b e; do
    gzip -dc "src/catalogs/${k}all.json.gz" >"work/${k}all.json"
done
python3 src/terminals.py k
"$compiler" -std=c++17 -O3 src/termsweep.cpp -o work/termsweep
"$compiler" -std=c++17 -O3 src/leanrank.cpp -o work/leanrank
work/termsweep <work/kscan >work/kfirst.dat
python3 src/sift.py k
work/leanrank <work/kjobs >work/kpairs13
python3 src/rank.py k k162
# The filename kpairs13 is a historical name. leanrank uses the eight-visit cap.
echo "Raw ranking written to work/k162.npy."
