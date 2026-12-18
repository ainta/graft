# Experimental leanVM extension

This [patch](graft.patch) adds support for GRAFT Wallet-Core and Wallet to [leanVM at 114ddac](https://github.com/leanEthereum/leanVM/tree/114ddac89af0f329d947238fa72920d668d45f76). It retains the 20-byte leanSPHINCS path. A GRAFT label carries 162 bits in a 21-byte slot. The extension places the two labels at the required Keccak input offsets and masks the unused bits on output. The compiler, interpreter, proof constraints, verifier and guest change together.

The three guests consume the original signatures and commit to all 40 bytes of each public key and message. The harness selects one scheme per process and uses public [fixtures](../simd/fixtures/). The guests and modified proof system have functional tests only. This repository makes no aggregation performance claim.

## Reproduce

From this directory, with Git, Python 3, rustup, a C toolchain and Rust 1.98.0 installed, run

~~~sh
./replay.sh
~~~

The script fetches one pinned upstream commit into a new directory, checks and applies the patch, and builds the two programs using the upstream lockfile. It tests the byte layout and replays a leaf of 16 distinct keys for each profile. A fresh verifier checks the proof and rejects changes to the first, 32nd and last bytes of a signed message. Set GRAFT_BUILD_DIR to an empty directory to choose where to keep the build.

The original [MIT](LICENSE-MIT) and [Apache-2.0](LICENSE-APACHE) notices accompany the upstream material. The patch is local to this research project.
