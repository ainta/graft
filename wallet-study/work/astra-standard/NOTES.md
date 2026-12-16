# Technical notes and reproduction instructions

[Results](RESULT.md) · [GRAFT-160 manuscript](https://github.com/ainta/graft/blob/main/v3/paper/GRAFT-160.tex) · [Lean proof scope](https://github.com/ainta/graft/blob/main/v3/lean/AUDIT-SCOPE.md) · [Discussion of signing limits and storage](https://ethereum-magicians.org/t/notes-on-comparison-between-leansphincs-vs-bonsai-vs-shrincs/30776)

## Profile 225

We use the manuscript’s 32-byte addresses, 162-bit labels, Keccak-256, SHAKE256 and 32-byte seed S. The profile number in each address is experimental. H denotes Keccak-256 and XOF denotes SHAKE256. A truncated label occupies 21 bytes, with the low 6 bits set to zero. Integers are big-endian. Unused fields are zero.

1. Split `H(A1(0) || S)` into a 19-byte prefix P and a 13-byte identifier I. All subsequent addresses for this key include P. Compute the top Merkle root Y and set `X = cut(H(A25(P) || I || Y))`. The public key is `P || X`.
2. Compute `ρ = XOF(A2(P) || S || m, 26)` for a message of exactly 40 bytes. Starting at zero, choose the first counter k for which `H(A3(P) || I || m || ρ || k)` is less than `D × floor(2^256/(1024D))`. Fail if the 32-bit counter space is exhausted. Path selection requires no knowledge of the top root Y.
3. Profile 225 uses `h=24, L=4, u=3, r=15, c=(0,1,1,1 | 2), e=2`. There are 7 fixed-sum words and `D = 2^24 × (8 × 112^15)^2` paths. Decode the accepted integer in mixed radix starting with the least significant digit. First extract a 24-bit index i. For each branch, select one of 8 initial owners and then, at each of 15 steps, one of 16 slots and one of 7 words. Order the words lexicographically.
4. Branches 0 and 1 use the graph from the manuscript. For roles 10–14, use indices 2i and 2i+1 for the two branches. Open both paths in full and combine the roots as `cut(H(A15(P,i) || R0 || R1))`. The bottom WOTS key authenticates this single fixed value. During verification the two paths can run in separate SIMD lanes while preserving the dependencies within each path.
5. Use three layers of WOTS and Merkle authentication, with tree heights 6, 9 and 9 from bottom to top. For layer t and global leaf index j, the address index for roles 20–23 is `(t << 28) + j`. Role 24 uses the global parent index, tree type `3+t` and height above the leaves. At each layer shift j right by the tree height. The child root assigned to each WOTS key is fixed. The signer provides no interface for authenticating another root with that key.
6. Of the 49 chains, 5 have length 8 and 44 have length 9. The target digit sum is 167. Apply the manuscript’s mixed-radix fixed-sum filter to each WOTS signature. The signer uses the first successful 32-bit counter. The verifier checks only the supplied counter.
7. The wire format is `ρ || kM || k0 || k1 || k2 || I || pack(nodes)`. Each counter occupies 4 bytes. The node sequence starts with the graph proofs for branches 0 and 1 in the manuscript’s format. Next come the bottom WOTS signature and 6 siblings, the middle WOTS signature and 9 siblings, and the top WOTS signature and 9 siblings. Pack labels consecutively at 162 bits each, padding only the end with zeros. Reject noncanonical padding and lengths.

The signature has `2 × (3 + 15 × 5) + 24 + 3 × 49 = 327` labels and occupies `55 + ceil(327 × 162 / 8) = 6,677` bytes. Verification takes 861 permutations in total. The message hash takes 1, the two graphs and their combination 307, the Merkle paths 24, each of the three WOTS signatures 176 and the final binding 1. A WOTS leaf takes 452 permutations. Top-level key generation takes `512 × 453 + 1 = 231,937`.

## Public auxiliary data and the trust boundary

From the seed and message, the device computes the fixed pair of bottom graphs, the entire bottom tree and the middle WOTS signature. It needs neither the top key nor the public key. The device returns `I || ρ || kM || k0 || k1 || pack(260 labels)`. The host supplies `k2 || pack(67 labels)`. Remove the padding from each part before packing the final signature.

Public auxiliary data consists of the public WOTS leaves and Merkle nodes of the top and middle trees, plus a fixed top WOTS signature and counter for each middle root. A device holding the seed or a trusted provisioning service must build each middle block for the first time. Once the host has the public data it can work without the seed. `compact.by_index` takes the public key, the high 18 bits of the index identifying the middle leaf, and the public leaf data for the top tree and block to construct the proof. Confirm the address through a trusted channel before distributing the public key or funding the address.

Treat a message as authorized once the device releases its response. Count the request even if the host discards the result. The cache can be deleted and regenerated. Using multiple devices or restoring a backup leaves the cumulative request count for the key unchanged. A host can withhold data, delay responses or learn the requested index. These affect availability and metadata privacy independently of forgery resistance.

## Numerical conditions

[low-rates.json](low-rates.json) and [fixed-rates.json](fixed-rates.json) store exact rational values. [proofcheck.py](proofcheck.py) checks the input structure, integer ranges, WOTS word counts at each layer, coverage, costs and the final inequality with denominator `2^408`. A separate argument is needed to establish a security theorem for this construction.

**Assumption.** The calculation assumes that the manuscript’s classical ideal-permutation model and hidden-table argument extend to the new roles and public auxiliary data. For one user, work counts direct forward and inverse permutation queries and final verification. For multiple users it also counts signing requests across all keys, including failures and repeats. The limit R applies only to the final target key. Each game fixes a single profile. The analysis gives no joint guarantee for mixed profiles.

**Two paths.** Given s signing requests at an index, let Z₀ and Z₁ denote the fractions of paths that can be opened in each branch. Under uniform mixed-radix selection, the two histories are independent conditional on the set of requests using that index. Different requests can supply different coordinates within a branch. Authentication of the combined root requires both branches, so the joint fraction is Z₀Z₁. For fixed s, the first and second moments are bounded by fₛ² and gₛ², respectively. Only then do we average over s. For the off-diagonal terms between indices, we use the manuscript’s monotonicity and negative correlation argument for visit counts.

For 225, `B=2^24` and `s ~ Bin(33,981,680, 1/B)`. The initial calculation uses a tail cutoff of 58 and a second-moment cutoff of 24. We used the manuscript’s `lean/scripts/levels.py` and `local_tables.cross_check` with J=8 and denominator 2^336, rounding products upward. We round the results before and after filtering up to multiples of 2^-200. A separate computation with `src/exact.py` and `reference/moments.py` recomputes the transitions and binomial probabilities with J=10 and denominator 2^432. Both calculations use the manuscript’s definition of supply and its two-moment method.

The following sufficient condition uses `U=2^40` with at most 2^27 WOTS keys across all layers and at most 2^46 label positions. For layer t, ηₜ bounds the probability of obtaining a particular WOTS target word on a fresh query. The message filter accepts with probability τ. K bounds the expected maximum covered fraction over all users.

```text
β₀ = 2^80 × [2 × 2^-256 + 2^-152 × (2^46 × 2^-162 + 2^27 × 2^-128)]
β₁ = U × (2^-256 + 2^-208)
   + (1 + 2^-72) × (2 × 2^-162 + Σ ηₜ)
   + τ K
β₀ + β₁ + 2^-200 < 2^-159
```

For profile 225, initial coincidences consume 0.0076% of the 159-bit budget, seed and salt guessing 0.1953%, structural matches 25%, WOTS 37.1260% and filtered coverage 17.5942%. Including the permutation transfer term gives 79.9231% in total. The original 24-byte salt would contribute `U × 2^-192 = 2^-152`, exceeding the 159-bit budget. A 26-byte salt reduces that term to `2^-168`. The initial cost includes accidental coincidences of complete identifiers and seeds separately.

**Steps still needed in the reduction**

- Tracing back from role 25 must turn a different I or top root into a fresh match with an assigned output. Role 3 identifies one user by P and I. Coincidences of the complete 256-bit identifier are counted separately.
- Give the observer all public Merkle nodes and the designated suffixes of every top-level WOTS signature that can be issued in advance. The inputs at the top, middle and bottom are fixed middle roots, bottom roots and graph pairs, respectively. Apply the manuscript’s fixed-sum argument at all three WOTS layers to recover the designated word and input.
- At role 15, both graph roots must have their assigned values and each branch must satisfy the manuscript’s supply condition. Formalization must cover adaptive query order, injectivity of the hidden-table swap and the correspondence between the real signer and the game with a public cache.
- The manuscript’s conservative allowance for sponge queries includes initial preparation. For `q ≤ 2^159` we use `(2^113 + q × 2^73)^2 ≤ q × 2^309`. This model gives no guarantee for implementation errors, side channels, faults, seed disclosure, malicious devices, a concrete instantiation with Keccak or quantum attacks.

**Expected and upper costs.** For profile 225, message selection takes about 1,024.03 trials on average and WOTS encoding about 1,337.53 trials. Counters are 32 bits. Applying the manuscript’s union bound over all contexts gives at most 1,683,790 logical permutations for prepared signing and 2,617,982 for seed recovery, except with probability at most 2^-160. Processing a final extra SIMD lane can add up to 3 and 4 calls, respectively, in C++. The [signing volume analysis](overrun.json) uses a longer tail cutoff of 164 and denominator 2^672. Decimal values above 159 bits quantify slack in the coefficient. The manuscript’s transfer argument covers only its stated range.

## Profile 230 without counters

Keep the same graph geometry and two branches and use Merkle heights 6, 10 and 9. Omit all four counters from the hash inputs. For the message path, decode the integer `SHAKE256(A3(P) || I || m || ρ, 80 bytes)` in mixed radix. Since the path count D is less than 2^384, reducing the 640-bit integer modulo D has total variation distance at most 2^-256 from uniform. We add `(UR+1) × 2^-256` for coupling the R paths of each of U users to uniform paths and accounting for a fresh query. Products of branch moments use denominator 2^672, a tail cutoff of 74 and a second-moment cutoff of 40.

WOTS uses 50 digits. The first 41 chains have length 10 and the last 9 have length 11. The target sum is 188. Compute the number N of words with that sum and use `H(A23 || child) mod N` as the lexicographic rank. Decode the rank by subtracting counts of possible suffixes for each admissible digit. Equal word lengths and sums prevent any distinct word from dominating another in every coordinate. The maximum probability of a word is `ceil(2^256/N)/2^256`. C++ uses a table of 192-bit integers. We checked 2,144 cases including boundary values against an independent Python integer implementation. The wire format is `ρ || I || pack(nodes)`.

## Reproduction

Use a C++17 compiler and the project’s Python environment. The test data consists of three public sequential seeds and public 40-byte messages. Run all commands from this directory. Keep Python assertions enabled by omitting `-O`. The scripts write results to `build/` and leave the original manuscript, source and Lean files unchanged.

**Quick checks.** The following commands check the main profiles. `smoke.sh` exercises the saved parameters and compares the results with an independent signer. Checking all stored metrics with `audit_local.py` requires the complete experimental data.

```sh
sh smoke.sh
sh scalar.sh
sh rank_test.sh
python3 -B cacheplans.py 225 222 230
../../.venv/bin/python3 -B overrun.py
python3 -B display.py
```

**Main benchmarks.** The `usage.sh` script measures the three original GRAFT wallet profiles, leanSPHINCS Standard and 225 in one process. It also tests packed public data and a top-tree-only cache for 225. The `lowbench.sh` and `fixedbench.sh` scripts each compare 225 with profiles designed for different priorities. Run them sequentially to limit interference from system load.

```sh
sh usage.sh
sh lowbench.sh > build/low-bench.log
sh fixedbench.sh > build/fixed-bench.log
```

**Full tests.** Regenerating everything takes several minutes or longer. If you use the saved vectors in `build/`, you can skip the expensive benchmarks.

```sh
mkdir -p build
export PYTHON=../../.venv/bin/python3
export TMPDIR="$PWD/build"
"$PYTHON" -B proofcheck.py > build/rates.log
"$PYTHON" -B proofcheck.py --dual > build/dual-rates.log
"$PYTHON" -B proofcheck.py --low > build/low-rates.log
"$PYTHON" -B proofcheck.py --fixed > build/fixed-rates.log
sh highbench.sh > build/high-bench.log
sh dualbench.sh > build/dual-bench.log
sh lowbench.sh > build/low-bench.log
sh fixedbench.sh > build/fixed-bench.log
for set in high dual low fixed; do
    "$PYTHON" -B verify_batch.py "--$set" > "build/$set-verified.log"
done
sh demo.sh 204 205 206 208 209 > build/high-demo.log
sh demo.sh 212 213 214 215 216 217 218 219 > build/dual-demo.log
sh demo.sh 220 221 222 223 224 225 226 227 > build/low-demo.log
sh demo.sh 228 229 230 231 232 233 234 235 > build/fixed-demo.log
sh stream.sh 80 > build/stream.log
sh stream.sh 10 --dual > build/dual-stream.log
sh stream.sh 20 --low > build/low-stream.log
sh stream.sh 8 --fixed > build/fixed-stream.log
"$PYTHON" -B compact.py 204 212 213 214 215 216 217 218 219 220 221 222 223 224 225 226 227 228 229 230 231 232 233 234 235 > build/compact.log
sh history.sh 212 220 222 225 228 230 > build/history.log
sh rank_test.sh > build/rank_test.log
sh smoke.sh > build/smoke-test.log
sh scalar.sh > build/scalar.log
python3 -B audit_local.py
"$PYTHON" -B replay.py
```

The optional `search_dual.py` and `fixed_scan.py` scripts repeat floating-point searches over approximately 290,000 and 600,000 graphs, respectively. We recheck the selected profiles in `choices.py` and `fixed.py` with integer arithmetic. The security calculations do not rely on the search estimates. The search establishes no global optimum.

[Original C++ signer](wallet.cpp) · [Two-path verification](dual.inc) · [Fixed-sum ranking](fixed_words.hpp) · [Independent verifier](independent.py) · [Public data assembly](helper.py) · [Packed cache](compact.py) · [Signature history](history.py) · [Streaming signer](stream.cpp)
