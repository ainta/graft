# Reproducing the Ethereum experiments

Use only the public deterministic test inputs in this repository. Everything below runs locally. The tests use no RPC, live wallet or transaction submission.

## Native verification on AWS

The [native study](simd/) provides the build, public fixtures and raw CSVs. Run `python3 simd/check.py` from this directory to reproduce the summaries without an AWS account. The [experimental leanVM extension](leanvm-extension/) has its own proof replay.

## Earlier experiments on an Apple M4 MacBook Air

The earlier runs used macOS on an Apple M4 MacBook Air with 24 GiB of memory, Apple Clang 17, Python 3.13 and Rust 1.98.0. The CPU also ran other workloads. Use the same compiler and machine for both rows of each timing comparison.

From the repository root, create an environment and check the published measurements.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r v3/requirements.txt
cd experiments/ethereum160
python3 check.py
```

The checker verifies the 80 new signatures and their signed limits, reconstructs the RLP and floor calculations, checks the original py-evm comparisons, binds the saved claims to their inputs and summarizes the CSVs. The commands below re-execute bytecode, replay proofs or repeat the calculations.

## Profiles

The IDs select fixed public parameters. 1 is leanSPHINCS Standard, 72 is Wallet, 77 is Wallet-Core, 0 is leanSPHINCS Automated and 68 is Relay. The [full table](../../v3/result/timing.json) also covers the seven other GRAFT profiles. Signatures in the frame records carry a 40-byte key and a 40-byte message followed by the detached signature. The message is a 32-byte frame digest followed by eight zero bytes.

## Frames and revm

Use Cargo and rustc from the same toolchain. For a rustup installation, these commands put Rust 1.98 first for the current shell.

```sh
rustup toolchain install 1.98.0 --profile minimal
export PATH="$(dirname "$(rustup which --toolchain 1.98.0 rustc)"):$PATH"
sh revm/run.sh
```

This runs [the harness](revm/src/main.rs) with the locked crate versions and checks both CSVs byte for byte. It calls the verifier and then an empty account in separate in-memory databases with the same input. Both calls use the same fork and gas limit. The difference in spent gas before the data floor isolates successful execution. Inputs to the verifier are the 32-byte public key hash, 32-byte digest, 40-byte public key and signature. The test exercises contract bytecode in an ordinary call. No wallet contract, frame transaction executor or mempool is involved.

`sh revm/run.sh --sign` also builds [the fixture signer](../../v3/native/fixture.cpp) with Apple Clang, uses one worker and regenerates the complete [test inputs](results/frames/) in a temporary directory. This can take several minutes. Each `.raw` contains 16 signed records. The corresponding `.rlp` contains the first complete transaction with its type byte. The [gas table](results/budgets.csv) contains one row per input. [EIP-8141](https://github.com/ethereum/EIPs/blob/141441ed76dd195ed3cdf05a6897ddd6410df05f/EIPS/eip-8141.md) and [EIP-8288](https://github.com/ethereum/EIPs/blob/141441ed76dd195ed3cdf05a6897ddd6410df05f/EIPS/eip-8288.md) are pinned to the same repository snapshot.

## leanVM with the upstream 20-byte guest

Use a fresh working directory. The [preparation script](leanvm/prepare.py) checks the upstream revision and copies only the parts needed for this build. It leaves the original checkout unchanged. The following assumes a native release build with Cargo's default target directory.

```sh
work=$(mktemp -d)
git init -q "$work/upstream"
git -C "$work/upstream" fetch --depth=1 https://github.com/leanEthereum/leanVM.git 114ddac89af0f329d947238fa72920d668d45f76
git -C "$work/upstream" checkout -q --detach FETCH_HEAD
python3 leanvm/prepare.py "$work/upstream" "$work/pilot"
(cd "$work/pilot" && cargo build --release --locked -j2 -p leanvm-bench --bins)
sh leanvm/replay.sh "$work/pilot/target/release"
python3 leanvm/measure.py "$work/pilot" > "$work/official160.csv"
```

The verifier runs on each [proof and claim list](results/proofs/) in a fresh process without raw signatures. During measurements, the host checks the 40-byte keys and messages in the list against the input records. The script runs a separate verifier for every trial. Set `--save "$work/newproofs"` to retain newly generated artifacts. Durations and RSS vary. Compare the guest hashes, cycles, Keccak rows and claim hashes with the [recorded results](results/official160.csv).

The benchmark uses a single guest per process. The two leanSPHINCS profiles use the upstream code and hints. The GRAFT program uses the [paper's generator](../../v3/vm/guest.py) with a mapping to the new five-cell claim encoding. The host uses a zero-padded buffer of the upstream signature type to transport each GRAFT example. It verifies round-trip serialization and passes the genuine signature prefix to the GRAFT hint builder. The guest checks the fixed frame message ending in eight zero bytes. The two schemes use separate bytecode and different keys and frame digests. This harness does not implement a mixed-scheme network protocol.

To collect per-function cycle counts for one Relay proof, run the command below after building. Profiling changes the host execution path, so its timings are excluded from the comparison.

```sh
GRAFT_ID=68 MATCHED_BATCH="$PWD/../../v3/result/distinct/p68.raw" DBG_PROF=1 \
  "$work/pilot/target/release/leanvm-bench" --prover experimental aggregate \
  --sphincs 1 --log-inv-rate 1 --repeat 1 --threads 4
```

The historical [four-worker control](results/leanvm.csv) uses the two experimental guests at `bbb3612`. To reproduce it separately, follow the [original VM build](../../v3/vm/build.sh) from `v3`, then return here and run `python3 vm_runs.py`. Those guests use an earlier 72-byte claim transport.

## Coverage

```sh
work=${work:-$(mktemp -d)}
python3 lifetime.py > "$work/lifetime.csv"
cmp "$work/lifetime.csv" results/lifetime.csv
```

For each profile, let $B$ be the number of retained indices and $s$ the number of visits to one of them in $N$ signing requests. The law is binomial with parameters $N,1/B$. The calculation uses 512-bit fixed-point endpoints and includes a tail of mass at most $2^{-250}$ at full coverage.

The [mean and paired recurrences](../../v3/reference/moments.py) give upper bounds for one covered target and two independent targets at each visit count. For FORS we use 17 independent trees with 1,024 leaves each. Two targets in one tree select the same leaf with probability 1/1,024. Otherwise both distinct leaves must have appeared. This gives the same numerators as the [upstream calculation](https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/scripts/certificates.py).

For GRAFT, the local table covers every visit count through the displayed cutoff. The pair calculation uses transfer depth 13 and at most 120 visits. Above the split, the high part uses the first moment. Let $F$ be the total mean bound before the filter, $H$ the mean contribution above the split and $S$ the second-moment contribution through that split. Across $U=2^{40}$ keys we use the smaller of $UF$ and

$$
\sqrt{U(S/B+F^2)} + UH.
$$

We minimize over the supported splits using [the same uncentered bound](../../v3/src/exact.py) for both schemes. The filter factor then multiplies both results. The final logarithms in the CSV are rounded to three decimals. These diagnostics omit the other terms in the security reduction.

## Cold signing

```sh
work=${work:-$(mktemp -d)}
sh wallet.sh > "$work/wallet.csv"
```

The two builds run one worker each in a new process for each of three public messages. Both use the same seed. The script rotates profile order, alternates builds and checks every output against [test-a](../../v3/result/test-a/). It records process CPU time, elapsed wall time and the macOS process high-water RSS in bytes. The starting and ending RSS readings are high-water marks. Subtracting them would not measure heap size. The recorded [cold-start results](results/wallet.csv) and [earlier wallet study](../../wallet-study/) were collected separately.
