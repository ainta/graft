#!/bin/sh
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD/build"
mkdir -p build
"${CXX:-c++}" -std=c++17 -O2 -DGS_SCALAR=1 -fsanitize=undefined -fno-sanitize-recover=undefined -pthread wallet.cpp -o build/scalar
for id in 225 230; do
    build/scalar "$id" 4 2 0 1 "build/scalar-$id" 0 >"build/scalar-$id.log"
    cmp "build/scalar-$id.raw" "build/smoke-$id.raw"
    grep '^restore' "build/scalar-$id.log"
done
