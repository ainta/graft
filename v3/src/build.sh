#!/bin/sh
# Local research benchmark for little-endian machines. From the package root.
set -eu
mkdir -p work
CXX=${CXX:-c++}
case $(uname -m) in
  arm64|aarch64) cpu=-mcpu=native ;;
  *) cpu=-march=native ;;
esac
python3 src/export.py
"$CXX" --version >work/compiler.txt
for k in lean gs fixture; do
   name=$k
   if [ "$k" = gs ]; then name=gp5; fi
   echo "$CXX -std=c++17 -O3 $cpu -DNDEBUG -pthread native/$k.cpp -o work/$name" >>work/compiler.txt
   "$CXX" -std=c++17 -O3 "$cpu" -DNDEBUG -pthread "native/$k.cpp" -o "work/$name"
done
cat work/compiler.txt
