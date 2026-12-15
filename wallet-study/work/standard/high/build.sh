#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "$(uname -m)" in arm64|aarch64) cpu=-mcpu=native;; *)cpu=-march=native;; esac
mkdir -p runs
cxx="${CXX:-c++}"
python3 -B choices.py
sed '/^int main(/,$d' ../../../native/paired.cpp >paired.hpp
sed -e '/^int main(/,$d' -e '/^#define main /d' -e '/^#undef main/d' -e 's|../../../native/paired.cpp|paired.hpp|' wallet.cpp >trial.hpp
"$cxx" -O3 "$cpu" -std=c++17 -DNDEBUG -pthread -I../../../native compare.cpp -o compare
{ uname -m; "$cxx" --version|head -2; if [ "$(uname)" = Darwin ]; then sysctl -n machdep.cpu.brand_string hw.ncpu; fi; } >runs/platform.txt
"$cxx" -O3 "$cpu" -std=c++17 -DNDEBUG -pthread -I../../../native stream.cpp -o stream
