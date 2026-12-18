#!/usr/bin/env bash
# Test independent single-state schedules. All algorithms keep the x8 path.
set -euo pipefail
mkdir -p .build data
python3 generate.py .build
flags=(-std=c++17 -O3 -pthread -DNDEBUG -march=native -I.build -I.)
"$CXX" "${flags[@]}" intel.cpp -o .build/one
.build/one >data/kernels.csv
python3 - <<'PY'
import statistics, csv
from pathlib import Path
values=list(csv.DictReader(open('data/kernels.csv')))
m=[statistics.median(float(row['ns_per_state']) for row in values if int(row['mode'])==j) for j in range(4)]
print("Microseconds per 1,000 serial calls",m)
best=min([2,3],key=lambda i:m[i])
choice=['scalar','previous','X86_PERM6','X86_PERM4'][best] if m[best]<0.97*m[1] else 'previous'
print('Selected',choice)
Path('data/selected.txt').write_text(choice+'\n')
PY
pick=$(cat data/selected.txt)
if [ "$pick" = previous ]; then exit 0;fi
"$CXX" "${flags[@]}" -D"$pick" primitive.cpp -o .build/primitive
.build/primitive
"$CXX" "${flags[@]}" -Iref/wallet-study/native driver.cpp -o .build/original
"$CXX" "${flags[@]}" -D"$pick" -Iwallet-study/native driver.cpp -o .build/tuned
.build/original </dev/null
.build/tuned </dev/null
