# GRAFT in Lean 4

The GP3 Ethereum profiles use the strong-unforgeability game in [leanSPHINCS](Upstream/Model/SufCma.lean). The adversary is classical and has forward and inverse access to one shared ideal permutation on 1,600 bits. The two hash domains use the Keccak-256 and SHAKE256 sponge definitions. The theorems quantify over adversaries and count adaptive signing requests.

## Results for the byte encoding

[WireTargets](Graft/WireTargets.lean) and [Correctness](Graft/Correctness.lean) state the results for 32-byte seeds, 36-byte public keys, fixed 36-byte messages and canonical signatures. Each row uses the same 32,610,000-request limit on the target user. The names below are in the `Graft.Wire` namespace.

| GRAFT-ETH | ID | Signature | One user | Up to 2⁴⁰ users | Correctness |
| --- | ---: | ---: | --- | --- | --- |
| Short | 17 | 2,460 B | `single_short143` | `many_short143_40` | `correct_short143` |
| Steady | 20 | 2,989 B | `single_steady` | `many_steady_40` | `correct_steady` |
| Verify | 15 | 2,989 B | `single_v1` | `many_v1_40` | `correct_v1` |

For every integer `q ≥ 1`, the probability of a strong forgery within the quota and work limit is at most `q / 2^b`. With one user, `b = 143` counts direct permutation queries and final verification calls. The multi-user figures below additionally charge one unit for every signing request across all users. Both rows give proved lower bounds under that convention.

| Scheme | ≤ 2¹⁰ users | ≤ 2²⁰ users | ≤ 2³⁰ users | ≤ 2⁴⁰ users |
| --- | ---: | ---: | ---: | ---: |
| Each of the three GRAFT-ETH profiles | 143 | 140 | 135 | 130 |
| [leanSPHINCS Automated](Upstream/Statements/Security.lean) | 139 | 136 | 133 | 130 |

[AllCalls](Graft/AllCalls.lean) also gives `b = max(143 − k, 0)` for up to `2^k` users when every permutation call of the mathematical scheme is charged. This includes key generation and signing. The probability of correctness failure is at most `q² / 2^436`, even when the seed and message are chosen after direct oracle queries.

The results apply to one fixed GP3 profile at a time, including [decoding and padding checks](Graft/WireCodec.lean). The C++ implementation, optimized tree cache, EVM bytecode and leanVM guest are tested separately. The guarantees concern classical ideal-permutation security. No post-quantum security category is inferred.

## Build and inspect

Use the pinned toolchain in [lean-toolchain](lean-toolchain) and dependencies in [lake-manifest.json](lake-manifest.json). With Elan and Git installed, start from this directory.

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build Graft
lake env lean Audit.lean
```

The audit prints each statement and the axioms used by its proof. The expected list for all 24 results is `propext`, `Classical.choice` and `Quot.sound`. Numerical data are checked using kernel reduction. Run `python3 scripts/audit.py` after the build for a check of the entire expected list. Some local distribution and occupancy checks use several GiB.

## Proof map

1. [PathMean](Graft/PathMean.lean) and [RouteChain](Graft/RouteChain.lean) track one or two target paths through a common random history.
2. [LocalProof](Graft/LocalProof.lean) proves local counting tables through eight visits. Larger states are bounded using nonnegativity, the unit bound, and Cauchy–Schwarz.
3. [Lane arithmetic](Graft/Lanes.lean), [the transition evaluator](Graft/Discrete.lean) and [LevelSound](Graft/LevelSound.lean) establish that the exact integer computation rounds upward. [CoverageProof](Graft/CoverageProof.lean) combines the checked per-occupancy values with the [second moment](Graft/CoverSecond.lean), the tail of the occupancy law and the maximum over users.
4. [RomSecurity](Graft/RomSecurity.lean) proves the adaptive random-oracle bound. [Transfer](Graft/Transfer.lean) applies the upstream permutation transfer and charges its quadratic loss to the full computation. [ConcreteSecurity](Graft/ConcreteSecurity.lean) instantiates each endpoint.
5. [CorrectContexts](Graft/CorrectContexts.lean) bounds exhaustion of both counter searches. [CorrectTyped](Graft/CorrectTyped.lean) connects this to the upstream correctness game.
6. [SignMode](Graft/SignMode.lean) proves the intermediate population bounds using [TierBound](Graft/TierBound.lean) and [TierRate](Graft/TierRate.lean). [WireSecurity](Graft/WireSecurity.lean) lifts the adaptive game from typed values to byte strings while preserving the counts relevant to a forgery.

## Optional regeneration

The following scripts regenerate only candidate numbers and proof sources. Python is unnecessary for verifying the checked-in Lean project. The optional cross-check imports the sibling [reference](../reference) implementation.

```sh
mkdir -p logs
python3 scripts/local_tables.py --cross-check
python3 scripts/levels.py
python3 scripts/level_constants.py
python3 scripts/level_runs.py
git diff --exit-code -- Graft
```

The [vendored upstream source](Upstream) is pinned at [ethereum/lean-sphincs a6d1db6](https://github.com/ethereum/lean-sphincs/tree/a6d1db60a25539857124079b45ddc0c08d9fca65/formal). Its MIT and Apache-2.0 notices are included. See [the scope audit](AUDIT-SCOPE.md) for implementation and model details.
