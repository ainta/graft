# GRAFT in Lean 4

The GP3 Ethereum profiles use the strong-unforgeability game in [leanSPHINCS](Upstream/Model/SufCma.lean). The adversary is classical and has forward and inverse access to one shared ideal permutation on 1,600 bits. The two hash domains use the Keccak-256 and SHAKE256 sponge definitions. The theorems quantify over adversaries and count adaptive signing requests.

## Endpoints

[ConcreteSecurity](Graft/ConcreteSecurity.lean) closes the numerical premises of [Targets](Graft/Targets.lean). [CorrectTyped](Graft/CorrectTyped.lean) bounds failure even when the seed and message are chosen after oracle queries. The following names are in the `Graft` namespace.

| GRAFT-ETH | ID | One user | Up to 2⁴⁰ users | Correctness |
| --- | ---: | --- | --- | --- |
| Short | 17 | `Rpm.single_short143` | `Rpm.many_short143` | `Correct.typed_short143` |
| Steady | 20 | `Rpm.single_steady` | `Rpm.many_steady` | `Correct.typed_steady` |
| Verify | 15 | `Rpm.single_v1` | `Rpm.many_v1` | `Correct.typed_v1` |

All six unforgeability statements cap the target key at 32,610,000 signing requests. For one user, the bound is `q / 2^143`, counting direct and final verification permutation calls. With up to 2⁴⁰ users the bound is `q / 2^130`. Here the work measure also counts signing requests across all users. The probability of correctness failure is at most `q² / 2^436` for `q ≥ 1`.

These results cover a mathematical scheme with typed keys, messages and signatures. The C++ implementation, optimized tree cache, EVM bytecode and leanVM guest are tested separately. No post-quantum security category is inferred.

## Build and inspect

Use the pinned toolchain in [lean-toolchain](lean-toolchain) and dependencies in [lake-manifest.json](lake-manifest.json). With Elan and Git installed, start from this directory.

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build Graft
lake env lean Audit.lean
```

The audit prints each statement and the axioms used by its proof. The expected list for all nine results is `propext`, `Classical.choice` and `Quot.sound`. Numerical data are checked using kernel reduction. Some local distribution and occupancy checks use several GiB.

## Proof map

1. [PathMean](Graft/PathMean.lean) and [RouteChain](Graft/RouteChain.lean) track one or two target paths through a common random history.
2. [LocalProof](Graft/LocalProof.lean) proves local counting tables through eight visits. Larger states are bounded using nonnegativity, the unit bound, and Cauchy–Schwarz.
3. [Lane arithmetic](Graft/Lanes.lean), [the transition evaluator](Graft/Discrete.lean) and [LevelSound](Graft/LevelSound.lean) establish that the exact integer computation rounds upward. [CoverageProof](Graft/CoverageProof.lean) combines the checked per-occupancy values with the [second moment](Graft/CoverSecond.lean), the tail of the occupancy law and the maximum over users.
4. [RomSecurity](Graft/RomSecurity.lean) proves the adaptive random-oracle bound. [Transfer](Graft/Transfer.lean) applies the upstream permutation transfer and charges its quadratic loss to the full computation. [ConcreteSecurity](Graft/ConcreteSecurity.lean) instantiates each endpoint.
5. [CorrectContexts](Graft/CorrectContexts.lean) bounds exhaustion of both counter searches. [CorrectTyped](Graft/CorrectTyped.lean) connects this to the upstream correctness game.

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

