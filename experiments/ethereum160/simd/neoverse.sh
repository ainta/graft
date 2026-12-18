#!/usr/bin/env bash
# Run on a host with SHA-3. First choose an instruction schedule, then choose
# the number of parallel lanes. The final sample uses different seeds.
set -euo pipefail
cxx="${CXX:-clang++}"
mkdir -p .build data
python3 generate.py .build
python3 armv2.py .build/all.S 0 1 4 5 7 8 12 16 20 100 104 105 107 112 120
flags=(-std=c++17 -O3 -DNDEBUG -pthread -mcpu=native -Xclang -target-feature -Xclang +sha3 -I.build)
"$cxx" "${flags[@]}" kernel.cpp .build/all.S -o .build/pilot
.build/pilot >data/kernels.csv
python3 calibrate.py rates data >.build/selected
read -r one pair mixed <.build/selected
echo "Graviton4 calibration. Scalar $one, pair $pair, eight $mixed"
shared=(-DNEO_PAIR="$pair")
if [ "$one" = -2 ]; then shared+=(-DNEO_SCALAR); fi
"$cxx" "${flags[@]}" -Iref/wallet-study/native driver.cpp -o .build/original
for v in neon mixed; do
  new=("${shared[@]}")
  if [ "$v" = mixed ]; then
    new+=(-DNEO_MIXED="$((mixed-100))")
    python3 armv2.py .build/$v.S "$pair" "$mixed"
  else
    python3 armv2.py .build/$v.S "$pair"
  fi
  "$cxx" "${flags[@]}" "${new[@]}" primitive.cpp .build/$v.S -o .build/primitive-$v
  .build/primitive-$v
  "$cxx" "${flags[@]}" "${new[@]}" -Iwallet-study/native driver.cpp .build/$v.S -o .build/$v
done
choice=$(python3 calibrate.py pick data)
echo "Wallet pilot chose $choice"
cp ".build/$choice" .build/tuned
cp ".build/primitive-$choice" .build/primitive
