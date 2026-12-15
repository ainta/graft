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
"${CXX:-c++}" -std=c++17 -O3 "$cpu" -DNDEBUG -pthread helper_demo.cpp -o build/helper_demo
profiles="${*:-196 197 198 202}"
for id in $profiles; do
  if ! test -s "build/$id.raw"; then
    if ! test -x build/wallet; then sh build.sh; fi
    build/wallet "$id" 1 1 0 1 "build/$id" 0 > "build/$id-demo.log"
  fi
  build/helper_demo "$id"
done
"${PYTHON:-../../.venv/bin/python3}" -B helper.py $profiles
