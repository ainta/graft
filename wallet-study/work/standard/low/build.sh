#!/bin/sh
# Combine the tested small-cache interface with the independent two-graph signer.
set -eu
cd "$(dirname "$0")"
case "$(uname -m)" in arm64|aarch64) cpu=-mcpu=native;; *)cpu=-march=native;; esac
cxx="${CXX:-c++}"
mkdir -p runs
printf '%s\n' '#define WALLET_AS_LIBRARY' '#include "../../astra-standard/wallet.cpp"' >trial.hpp
for t in compare stream; do
    sed 's|#include "transport.hpp"|#include "../high/transport.hpp"|' "../high/$t.cpp" >"$t.cpp"
    "$cxx" -O3 "$cpu" -std=c++17 -DNDEBUG -pthread -I../../../native "$t.cpp" -o "$t"
done
{ uname -m; "$cxx" --version|head -2; if [ "$(uname)" = Darwin ]; then sysctl -n machdep.cpu.brand_string hw.ncpu; fi; } >runs/platform.txt
