#!/bin/sh
# Run from experiments/ethereum160 on Apple Silicon. Each run uses one worker.
set -eu
test "$(uname -m)" = arm64 || { echo "This comparison targets Apple Silicon." >&2; exit 1; }
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cxx=${CXX:-clang++}
"$cxx" -std=c++17 -O3 -DNDEBUG -pthread -mcpu=native wallet.cpp -o "$tmp/native"
"$cxx" -std=c++17 -O3 -DNDEBUG -pthread -mcpu=generic -march=armv8-a -DGS_SCALAR wallet.cpp -o "$tmp/portable"
otool -tvV "$tmp/portable" > "$tmp/assembly"
if grep -E '[[:space:]](eor3|rax1|xar|bcax)[.[:space:]]' "$tmp/assembly" >/dev/null; then
    echo 'Unexpected Arm SHA-3 instruction in the portable binary' >&2
    exit 1
fi
echo 'id,message_index,paired_arm_sha3,keygen_permutations,sign_permutations,start_peak_rss_bytes,peak_rss_bytes,wall_ms,cpu_ms'
for msg in 0 1 2; do
    case "$msg" in
        0) ids='1 72 77' ;;
        1) ids='77 1 72' ;;
        2) ids='72 77 1' ;;
    esac
    for id in $ids; do
        if [ $(( (msg+id)%2 )) -eq 0 ]; then
            "$tmp/native" "$id" "$msg"
            "$tmp/portable" "$id" "$msg"
        else
            "$tmp/portable" "$id" "$msg"
            "$tmp/native" "$id" "$msg"
        fi
    done
done
