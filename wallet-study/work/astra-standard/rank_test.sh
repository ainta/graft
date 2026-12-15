#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p build
export TMPDIR="$PWD/build"
"${CXX:-c++}" -std=c++17 -O2 -pthread rank_test.cpp -o build/rank_test
"${PYTHON:-../../.venv/bin/python3}" -B rank_test.py
