#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -B choices.py
mkdir -p build
export TMPDIR="$PWD/build"
case "$(uname -m)" in
  arm64|aarch64) cpu=-mcpu=native ;;
  *) cpu=-march=native ;;
esac
CXX="${CXX:-c++}"
"$CXX" -std=c++17 -O3 "$cpu" -DNDEBUG -pthread "$@" wallet.cpp -o build/wallet
