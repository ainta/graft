#!/bin/sh
# Needs the source checkout and Rust. Run from the package root.
set -eu
rev=bbb3612a0fa14ecc0a0f7e829a2ad78e20eb7138
if [ ! -d work/leanVM ];then
  mkdir -p work
  git clone --no-checkout https://github.com/leanEthereum/leanVM.git work/leanVM
  git -C work/leanVM checkout --detach "$rev"
fi
test "$(git -C work/leanVM rev-parse HEAD)" = "$rev"
git -C work/leanVM diff --quiet "$rev" --
python3 vm/patch.py
python3 vm/layout.py
python3 vm/guest.py
python3 vm/lean160.py
cd work/pilot
cargo build --locked --release -j2 -p leanvm-bench --bins
