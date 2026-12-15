#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "$(uname -m)" in arm64|aarch64) cpu=-mcpu=native;; *)cpu=-march=native;; esac
sed '/^int main(/,$d' ../astra-standard/stream.cpp >heap-stream.hpp
"${CXX:-c++}" -O3 "$cpu" -std=c++17 -DNDEBUG -pthread -I../astra-standard heap.cpp -o heap-probe
./heap-probe "$@"
