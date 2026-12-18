# GRAFT-160

Stateless signatures via guarded sharing. The comparison is fixed to the 40-byte parameters of [ethereum/lean-sphincs at 27c690a](https://github.com/ethereum/lean-sphincs/tree/27c690a43fef4df2077002ab50bbbd0fd5c79f49). The name refers to the comparison target. GP5 uses 162-bit labels.

[Interactive comparison](output/GRAFT-160.html) · [Paper](https://github.com/ainta/graft/blob/eprint-v1/v3/output/pdf/GRAFT-160.pdf) · [Standalone TeX](https://github.com/ainta/graft/blob/eprint-v1/v3/paper/GRAFT-160.tex) · [Lean claims](lean/Graft/FastTargets.lean) · [Proof guide](lean/AUDIT-SCOPE.md) · [Reproduction](REPRODUCE.md)

**Wallet-Core** signs a 40-byte message with a 3,819-byte signature. Verifying it takes 391 Keccak-f permutations, compared with 920 for leanSPHINCS Standard. The [AWS study](https://github.com/ainta/graft/tree/artifact-v1/experiments/ethereum160/simd) compares optimized implementations on Graviton4 and Xeon. Relay is the paper’s high-volume instance.

## Measured profiles

All entries use a 32-byte seed, a 40-byte public key and a 40-byte message. The first four rows allow 130,687 requests per target key. The remaining rows allow 33,981,680. Each security statement fixes one profile.

| Scheme | Bytes | Verify permutations | Sign ms | Verify µs | Setup s |
|---|---:|---:|---:|---:|---:|
| **Wallet-Core** | **3,819** | **391** | **9.50** | **51.2** | **0.134** |
| leanSPHINCS Standard | 6,772 | 920 | 5.99 | 74.0 | 0.009 |
| Wallet | 3,799 | 567 | 6.83 | 70.8 | 0.239 |
| Wallet-Short | 2,928 | 636 | 36.38 | 71.4 | 0.174 |
| leanSPHINCS Automated | 6,772 | 920 | 6.95 | 74.0 | 8.666 |
| **Relay** | **3,981** | **399** | **20.19** | **52.6** | **25.720** |
| Core | 3,981 | 399 | 11.36 | 52.4 | 62.446 |
| Short | 3,090 | 644 | 37.58 | 73.0 | 55.252 |
| Swift | 3,961 | 575 | 6.56 | 72.0 | 58.478 |
| Balanced | 3,495 | 490 | 16.72 | 62.0 | 66.128 |
| Verify | 4,467 | 326 | 20.17 | 39.7 | 47.338 |
| Verify-Fast | 4,649 | 336 | 10.99 | 41.0 | 46.610 |

These earlier times are medians on an Apple M4 MacBook Air, using local C++ programs. Signing and verification use one thread. Setup uses ten threads. Each setup has three observations. Swift reached 102.66 seconds in one run. Relay took 25.15–26.29 seconds. Core and Relay have identical length and verification work. Core doubles the setup work and saves about half the signing work.

Use [vector.json](result/vector.json) for the paired and scalar verification comparison from the same experiment. [timing.json](result/timing.json) contains setup and signing results, plus an earlier scalar verifier recorded alongside signing. Its verification observations belong to that timing series. The article uses the alternating verification study for both designs.

## Security scope

The [Lean inventory](lean/Audit.lean) includes 270 declarations across ten profiles. The [clean build](lean/logs/build_clean.log) and [axiom report](lean/logs/verified.txt) accompany the source. The [upstream comparison statements](upstream/current/Security.lean) and [cost statements](upstream/current/CLAIMS-Costs.lean) use the same public game and quota conventions. Earlier infrastructure at [a6d1db6](https://github.com/ethereum/lean-sphincs/tree/a6d1db60a25539857124079b45ddc0c08d9fca65/formal) provides the transfer and probability library. [CurrentModel](lean/Graft/CurrentModel.lean) bridges the budget interfaces.

For each fixed profile the strong-forgery event has probability at most `q / 2^b` in the classical ideal random permutation model. One user gets b = 159. At most 2⁴⁰ users get b = 144 for Automated or b = 140 for Standard. The single-user work count includes direct permutation calls in both directions and final verification. Multi-user work also counts one per signing request across all users. Repeats and failures count. The quota applies to the final target. See [the exact rate fractions](result/bounds.json). Relay uses 99.9292% of the 144-bit sufficient inequality, including its transfer allowance.

The proof covers the sparse-cache mathematical algorithm on canonical byte strings. It does not establish correctness of the C++ binary, bytecode or aggregation guest. The analysis gives no concrete quantum bound, independent audit, Ethereum adoption or NIST designation. Use only public test inputs with these research programs.

## Ethereum experiments

[Native verification, contract costs and coverage beyond the quota](https://github.com/ainta/graft/tree/artifact-v1/experiments/ethereum160) use the same 40-byte message and key lengths. The [experimental leanVM patch](https://github.com/ainta/graft/tree/artifact-v1/experiments/ethereum160/leanvm-extension) includes a proof replay.
