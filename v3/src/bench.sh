#!/bin/sh
# Run from the package root. Use the same symbols, fixed seeds and distinct 40-byte inputs for every round.
set -eu
out=$1
shift
mkdir -p "$out"
printf '%s\n' "$*" >"$out/order"
for i in "$@"; do
  date -u
  if [ "$i" = 0 ]; then
    work/lean 20 10 1 80 10 "$out/p0" >"$out/p0.log"
  elif [ "$i" = 1 ]; then
    work/lean 10 10 1 80 10 "$out/p1" >"$out/p1.log"
  else
    work/gp5 bench "$i" 10 1 80 10 "$out/p$i" >"$out/p$i.log"
  fi
  head -1 "$out/p$i.log"
  if [ "$out" != result/test-a ] && [ -f "result/test-a/p$i.raw" ]; then
    cmp "result/test-a/p$i.raw" "$out/p$i.raw"
  fi
done
