#!/bin/sh
# Context only. Uses upstream's 18-byte path and upstream's own key pool.
set -eu
unset GRAFT_ID MATCHED_BATCH MATCHED_SAVE
cd work/pilot
mkdir -p ../../result/legacy
for order in a b c; do
    target/release/leanvm-bench --prover experimental aggregate --sphincs 16 \
        --log-inv-rate 1 --repeat 3 --threads 10 >"../../result/legacy/$order.log" 2>&1
done

