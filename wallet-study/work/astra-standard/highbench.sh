#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p build
export TMPDIR="$PWD/build"
python3 -B choices.py
case "$(uname -m)" in
  arm64|aarch64) cpu=-mcpu=native ;;
  *) cpu=-march=native ;;
esac
"${CXX:-c++}" --version >build/compiler.txt
"${CXX:-c++}" -std=c++17 -O3 "$cpu" -DHIGH_SERIES -DNDEBUG -pthread compare.cpp -o build/high
for offset in 0 37 93; do
   build/high "$offset" 8 80 >"build/high-$offset.csv"
   grep -E '^(setup|done),' "build/high-$offset.csv"
done
python3 -B compare.py --high
