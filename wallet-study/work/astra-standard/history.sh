#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p build
export TMPDIR="$PWD/build"
case "$(uname -m)" in
  arm64|aarch64) cpu=-mcpu=native ;;
  *) cpu=-march=native ;;
esac
"${CXX:-c++}" -std=c++17 -O3 "$cpu" -DNDEBUG -pthread history_demo.cpp -o build/history_demo
profiles="${*:-225 230}"
build/history_demo $profiles
"${PYTHON:-../../.venv/bin/python3}" -B history.py $profiles
