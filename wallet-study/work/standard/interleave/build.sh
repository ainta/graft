#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "$(uname -m)" in arm64|aarch64) cpu=-mcpu=native;; *)cpu=-march=native;; esac
"${CXX:-c++}" -O3 "$cpu" -std=c++17 -DNDEBUG -pthread -I../../../native sample.cpp -o sample
