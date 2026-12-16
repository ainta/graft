#!/bin/sh
# Verify every cost using a local in-memory EVM. --sign also regenerates
# the 80 deterministic signature records, which takes several minutes.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
v3=$(CDPATH='' cd "$here/../../../v3" && pwd)
out="$here/../results"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
run() {
    cargo run --quiet --locked -j 1 --manifest-path "$here/Cargo.toml" -- "$v3/result" "$@"
}
run > "$tmp/replay.csv"
cmp "$tmp/replay.csv" "$out/replay.csv"
run "$out/frames" > "$tmp/fresh.csv"
cmp "$tmp/fresh.csv" "$out/fresh.csv"
if [ "${1:-}" = "--sign" ]; then
    "${CXX:-c++}" -std=c++17 -O3 -mcpu=native -DNDEBUG -pthread "$v3/native/fixture.cpp" -o "$tmp/fixture"
    python3 "$here/fresh.py" "$tmp/fixture" "$tmp"
    diff -r "$out/frames" "$tmp/frames"
    cmp "$out/budgets.csv" "$tmp/budgets.csv"
fi
