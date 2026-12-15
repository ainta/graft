#!/bin/sh
set -eu
# The three orders put each implementation at different positions in a run.
# The input set and key stay fixed. Do not benchmark during other builds.
mkdir -p work
sh src/bench.sh result/test-a 0 62 64 63 65 61 67 1 77 71 72
sh src/bench.sh result/test-b 72 71 77 1 67 61 65 63 64 62 0
sh src/bench.sh result/test-c 64 63 65 61 67 0 62 71 1 72 77
sh src/bench.sh result/relay-a 68
sh src/bench.sh result/relay-b 68
sh src/bench.sh result/relay-c 68
for r in a b c; do cp "result/relay-$r"/p68.* "result/test-$r/"
  echo 68 >>"result/test-$r/order"
done
python src/report.py test-a test-b test-c >result/timings.txt
cat result/timings.txt
python src/check.py result/test-a --sign >result/crosscheck-final.log
cat result/crosscheck-final.log
