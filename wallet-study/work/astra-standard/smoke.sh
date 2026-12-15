#!/bin/sh
# Quick cross-check using the shipped public parameter file and no cloud services.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p build
export TMPDIR="$PWD/build"
case "$(uname -m)" in
  arm64|aarch64) cpu=-mcpu=native ;;
  *) cpu=-march=native ;;
esac
PYTHON="${PYTHON:-../../.venv/bin/python3}"
CXX="${CXX:-c++}"
"$PYTHON" -B proofcheck.py 225 230
"$CXX" -std=c++17 -O3 "$cpu" -DNDEBUG -pthread wallet.cpp -o build/smoke
"$CXX" -std=c++17 -O3 "$cpu" -DNDEBUG -pthread helper_demo.cpp -o build/smoke-helper
for i in 225 230; do
    build/smoke "$i" 4 2 0 2 "build/smoke-$i" 0 > "build/smoke-$i.log"
    build/smoke-helper "$i"
done
"$PYTHON" -B - <<'PY'
from independent import test,here
from helper import fixture
from compact import check
for idx in [225,230]:
    vector=here/f'build/smoke-{idx}.raw'
    test(idx,vector)
    fixture(idx,vector)
    check(idx)
PY
sh history.sh 225 230
