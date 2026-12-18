#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
sha256sum --quiet -c SHA256SUMS
sudo env DEBIAN_FRONTEND=noninteractive apt-get -qo Acquire::Retries=3 update >install.log 2>&1
sudo env DEBIAN_FRONTEND=noninteractive apt-get -yq -o Acquire::Retries=3 install --no-install-recommends clang-18 build-essential python3 >>install.log 2>&1
mkdir -p data
cp SHA256SUMS data/
lscpu >data/lscpu.txt
lscpu --extended=CPU,NODE,SOCKET,CORE,ONLINE >data/topology.txt
python3 - <<'PY'
import subprocess
info=[x.split(',') for x in subprocess.check_output(['lscpu','-p=CPU,NODE,SOCKET,CORE'],text=True).splitlines() if not x.startswith('#') and 1<=int(x.split(',')[0])<=4]
assert len({(x[2],x[3]) for x in info})==4 and len({x[1] for x in info})==1
PY
export CXX=clang++-18
"$CXX" --version >data/compiler.txt
case "$(uname -m)" in
  aarch64) grep -wq sha3 /proc/cpuinfo
           flags=(-mcpu=native -Xclang -target-feature -Xclang +sha3)
           ops='[[:space:]](eor3|xar|rax1|bcax)[[:space:]]' ;;
  x86_64)  grep -wq avx512f /proc/cpuinfo
           flags=(-march=native)
           ops='[[:space:]](vpternlogq|vprolq|vprolvq)[[:space:]]' ;;
  *) exit 1 ;;
esac
"$CXX" "${flags[@]}" -dM -E -x c++ /dev/null | grep -E '(SHA3|AVX512|NEON|__clang_version__)' >data/macros.txt
echo 'Building original and tuned'
bash build.sh 2>&1 | tee data/build.log
for name in original tuned; do
    objdump -d ".build/$name" | awk -v regex="$ops" '$0~regex {n++}END{print n+0}' >"data/$name-ops.txt"
    echo "$name instruction sites $(cat "data/$name-ops.txt")"
done
test "$(cat data/tuned-ops.txt)" -gt 0
sha256sum .build/{original,tuned,primitive,rounds-arm.inc,rounds-x86.inc} >data/build.sha256
taskset -c 1,2,3,4 python3 -u measure.py data --cpus 1,2,3,4 | tee data/run.log
tar czf data.tar.gz data
sha256sum data.tar.gz
