#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .build
python3 generate.py .build
cxx="${CXX:-clang++}"
extra=(-I.)
case "$(uname -m)" in
  arm64|aarch64)
    cpu=(-mcpu=native -Xclang -target-feature -Xclang +sha3)
    if [ "$(uname -s)" = Linux ] && grep -wq sha3 /proc/cpuinfo; then
      python3 armv2.py .build/selected.S 20 120
      extra=(-DNEO_SCALAR -DNEO_PAIR=20 -DNEO_MIXED=20 .build/selected.S)
    elif [ "$(uname -s)" = Linux ]; then
      echo 'This build requires Arm SHA3' >&2; exit 1
    fi ;;
  x86_64)
    cpu=(-march=native)
    if ! "$cxx" -march=native -dM -E -x c++ /dev/null | grep -w '__AVX512F__' >/dev/null; then
      echo 'This build requires AVX-512F' >&2; exit 1
    fi
    extra=(-DX86_PERM6) ;;
  *) echo 'Requires Arm SHA3 or Intel AVX-512F' >&2; exit 1 ;;
esac
flags=(-O3 -DNDEBUG -pthread -std=c++17 "${cpu[@]}" -I.build -I.)
"$cxx" "${flags[@]}" "${extra[@]}" primitive.cpp -o .build/primitive
.build/primitive
"$cxx" "${flags[@]}" -Iref/wallet-study/native driver.cpp -o .build/original
"$cxx" "${flags[@]}" "${extra[@]}" -Iwallet-study/native driver.cpp -o .build/tuned
.build/original </dev/null
.build/tuned </dev/null
