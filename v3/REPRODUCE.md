# Reproducing the GRAFT-160 snapshot

Start in the extracted package directory. The [HTML comparison](output/GRAFT-160.html) opens locally without a server or network access. Its two download buttons export the evidence embedded in the page. The [paper source](https://github.com/ainta/graft/blob/eprint-v1/v3/paper/GRAFT-160.tex) is a standalone LaTeX file.

## Evidence already in the package

| Subject | Data and procedure |
|---|---|
| Final parameter tuples and alternative integer estimates | `result/parameters.json`, `result/wallet.json` |
| Integer tests used in the theorem | `result/bounds.json`, `lean/Graft/Numeric.lean` |
| Final signatures, keys and raw measurements | `result/test-a`, `result/test-b`, `result/test-c`, `result/timing.json` |
| Matched scalar and paired verification | `result/verification.csv`, `result/vector.json` |
| Frame encoding, bytecode and interpreter measurements | `result/frames`, `result/evm`, `result/evm.json` |
| Proofs using one key per batch | `result/vm-{a,b,c,batch}`, `result/vm.json` |
| Proofs using sixteen distinct keys per batch | `result/distinct`, `result/vm-distinct-{a,b,c}` |
| Reference 18-byte guest | `result/legacy` |
| Logged Lean build and axiom inventory | `lean/logs` |
| Generator, scalar signature, public-tree and proof replay reports | `result/generation.log`, `result/crosscheck-final.log`, `result/roots.log`, `result/replay.log` |

The raw files contain only public regression fixtures. Each native `pID.raw` is a concatenation of records with a 40-byte public key, 40-byte message and fixed-size signature. `pID.pk` and `pID.sig` are the first public key and signature. Profile IDs 0 and 1 are local labels for leanSPHINCS Automated and Standard. GRAFT IDs 61–68 and 71–77 are sparse, with the full list in the [parameter table](README.md#measured-profiles).

## Reading stored results

Python 3.13 was used with the versions in `requirements.txt`. Keep Python assertions enabled. Work in a fresh copy when re-running experiments, since measurement scripts write into `result`. The checksum manifest refers to the distributed files.

```sh
shasum -a 256 -c SHA256SUMS
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 src/linkage.py
python3 src/fast_targets.py --check
python3 lean/scripts/audit.py lean/logs/audit.log
python3 paper/article.py --check
python3 paper/check_tables.py --recompute
python3 src/check.py result/test-a --sign
```

Checking the saved `audit.log` reads the existing axiom report. A new Lean run is a separate step below. The scalar check verifies all 960 native records, repeats the first signing operation for each GRAFT profile using the supplied upper authentication path, and checks rejection on modified inputs. Public native test seeds are the bytes 00 through 1f in order. The 80 native messages start with bytes 00 through 27, with the record index XORed into the final big-endian word. Frame fixtures use separate digests.

The optional Go program reconstructs upper trees from the public seed with a separate Keccak and SHAKE implementation, then compares the root and all paths in each requested profile. For example, from `roots` run `GOMAXPROCS=4 go run . 77` for Wallet-Core. Running with no IDs computes all twelve trees and involves billions of hashes. The Go module requires Go 1.25 or later.

## Lean

Use Elan and the version pinned in `lean/lean-toolchain`. The initial fetch requires the dependency sources and, for a fast build, the mathlib cache. The project needs no private repositories. Read `lean/AUDIT-SCOPE.md` for the proof structure.

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build Graft
python3 scripts/audit.py
cd ..
```

The recorded build started with an empty project build directory and existing dependency packages. The 7,241 jobs include prerequisite and cached dependency jobs. The axiom check runs `lean/Audit.lean` and requires exactly the 270 named entries, with only `propext`, `Classical.choice` and `Quot.sound` allowed. Each algorithm is defined for one fixed profile.

## Parameter calculations

```sh
python3 src/regenerate.py
python3 src/certificate.py result/parameters.json
python3 src/certificate.py result/wallet.json
```

The regeneration command uses a temporary directory. It generates two certificates, C++ constants and nine Lean data modules and compares them to the distributed ones. The scalar numerical checker uses finer local rows through 13 visits. Lean uses its own checked rows through eight visits. The reported security exponents rely on the latter. `paper/article.py` reads the integer coverage and filtered numerators from the theorem applications to produce the exact utilization fractions in `result/bounds.json`.

The optional command `sh src/search.sh` rebuilds the terminal-guard screening grid from two archived search catalogs. It writes approximate rankings to `work`. Search pruning uses floating-point estimates and manually chosen workload windows. The selected profiles are explicit in `src/profiles.py` and `src/wallet.py`. They include manual changes to the group split and filter. Neither security nor reproduction of the final parameters requires an optimizer to make the same choices.

## Measurements

The native programs require a C++17 compiler on a little-endian host. The measurements used ARM SHA-3 instructions. On another host the portable fallback can change relative performance. Run benchmarks separately from builds. The supplied logs often suffice without running these commands.

```sh
sh src/build.sh
sh src/runs.sh
sh src/vector.sh
```

The first measurement script runs setup and signing in three orders. The verification study uses the unmodified native batches and a separate one-thread executable. Every profile has 960 observations per path with ten checks each. The first path alternates. The packet preserves raw inputs and observations. Setup and signing results include all runs.

The stored EVM bytecodes let the interpreter run without an installed Solidity compiler. To rebuild the reference wrapper, `python3 evm/lean.py` uses Foundry with solc 0.8.39 already installed. The upstream verifier uses its configured optimizer, and the custom claim wrapper uses 100,000 optimizer runs to stay within the deployed code size limit. The GRAFT verifier comes from `evm/contract.py`. To use the recorded frame inputs run

```sh
python3 evm/measure.py 0 1 61 62 63 64 65 67 68 71 72 77
python3 evm/report.py
```

The leanVM replay needs Git, Cargo, Rust and the dependency set of the pinned checkout. `vm/build.sh` clones upstream into `work/leanVM` and creates a separate benchmark copy under `work/pilot`. It leaves the checkout unchanged. The guest source, fixture transport and replay entry point are local. No prover arithmetic or verifier protocol changes are needed.

```sh
sh vm/build.sh
python3 vm/replay.py
python3 vm/multikey.py check
```

To generate fresh proofs from the distributed witnesses, use `sh vm/bench.sh`, `python3 vm/multikey.py run check` and `sh vm/legacy.sh`. The proof bytes and wall times may vary. The scripts check the claim bytes and that the guest hash agrees with the recorded source. The control uses its own data. No source in this package submits a transaction or deploys a contract.

## Rebuilding the paper and interactive page

The [paper release](https://github.com/ainta/graft/tree/eprint-v1/v3/paper) includes the standalone TeX file. From the v3 directory of that release, run

~~~sh
python3 site/build.py
mkdir -p output/pdf
tectonic --outdir output/pdf paper/GRAFT-160.tex
~~~

The program `paper/article.py --check` compares the theorem constants with `result/bounds.json`. The separate `paper/check_tables.py --recompute` command rebuilds the two occupancy vectors from the local counting rules, compares them with the Lean constants, and checks the paper’s rates, costs and rounding. Neither command edits the TeX file.
