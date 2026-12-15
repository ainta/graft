#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p build
export TMPDIR="$PWD/build"
sh build.sh
# Fixed parameter order rotates with the seed. In every run setup and
# full cache creation use 8 threads. Sign and verify use a single thread.
for offset in 0 37 93; do
 case "$offset" in
    0) ids="196 197 198 202" ;;
   37) ids="202 198 196 197" ;;
   93) ids="197 196 202 198" ;;
 esac
 for id in $ids; do
    stem="build/$id-$offset"
    if test "$offset" = 0; then stem="build/$id"; fi
    build/wallet "$id" 80 8 1 12 "$stem" "$offset" > "$stem.log"
    head -3 "$stem.log"; tail -1 "$stem.log"
 done
done
