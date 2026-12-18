#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
rev=114ddac89af0f329d947238fa72920d668d45f76
if [[ -z "${GRAFT_BUILD_DIR:-}" ]]; then
    mkdir -p build
    GRAFT_BUILD_DIR=$(mktemp -d "$here/build/run.XXXXXX")
fi
mkdir -p "$GRAFT_BUILD_DIR"
work=$(cd "$GRAFT_BUILD_DIR" && pwd)
if [[ -n "$(ls -A "$work")" ]]; then
    echo "Choose an empty GRAFT_BUILD_DIR" >&2
    exit 1
fi
echo "Build directory $work"
cd "$work"
git init -q leanVM
cd leanVM
git fetch -q --no-tags --depth=1 https://github.com/leanEthereum/leanVM.git "$rev"
git checkout -q --detach FETCH_HEAD
test "$(git rev-parse HEAD)" = "$rev"
git apply --check --whitespace=error "$here/graft.patch"
git apply --whitespace=error "$here/graft.patch"
export PATH="$(dirname "$(rustup which --toolchain 1.98.0 rustc)"):$PATH"
export CARGO_TARGET_DIR="$work/target" CARGO_PROFILE_RELEASE_DEBUG=0 CARGO_PROFILE_RELEASE_STRIP=none
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS RUSTC RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER
cargo build --locked --release -j "${BUILD_JOBS:-3}" -p leanvm-bench --bin leanvm-bench --bin check-proof
cargo test --locked --release -j "${BUILD_JOBS:-3}" -p isa --test wallet_slots
python3 "$here/replay.py" "$work"
