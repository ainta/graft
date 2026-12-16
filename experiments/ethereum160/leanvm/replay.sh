#!/bin/sh
# The verifier process receives a guest selection, a proof and the claim list.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
bin=${1:?path to the release binaries}
unset MATCHED_BATCH MATCHED_SAVE
for j in 0 68 1 77; do
    GRAFT_ID="$j" "$bin/check-proof" "$here/../results/proofs/n16_p${j}_1"
done
