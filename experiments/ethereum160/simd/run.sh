#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 prepare.py
cd build/run
./build.sh
python3 measure.py .build/measurements "$@"
