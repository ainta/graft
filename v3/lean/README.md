# GRAFT-160 in Lean 4

This directory checks the GP5 byte-level specification against the classical random permutation model. Start with [the statement inventory](Audit.lean). The [scope note](AUDIT-SCOPE.md) explains what each statement covers.

## Public results

All profiles take a 32-byte seed and a 40-byte message and return a 40-byte public key. The signing quota counts every request for the key chosen in the forgery, including repeats and failures. Security is stated separately for a fixed profile.

| Profile | Tag | Signature (B) | Verification calls | Request quota |
|---|---:|---:|---:|---:|
| Short | 61 | 3,090 | 644 | 33,981,680 |
| Swift | 62 | 3,961 | 575 | 33,981,680 |
| Balanced | 63 | 3,495 | 490 | 33,981,680 |
| Verify | 64 | 4,467 | 326 | 33,981,680 |
| Verify-Fast | 65 | 4,649 | 336 | 33,981,680 |
| Core | 67 | 3,981 | 399 | 33,981,680 |
| Relay | 68 | 3,981 | 399 | 33,981,680 |
| Wallet-Short | 71 | 2,928 | 636 | 130,687 |
| Wallet | 72 | 3,799 | 567 | 130,687 |
| Wallet-Core | 77 | 3,819 | 391 | 130,687 |

For every integer q ≥ 1, the probability of a successful strong forgery within the quota and work limit is at most q / 2ᵇ. Single-user work counts direct permutation queries in either direction and final verification. Multi-user work adds one unit for each signing request across all users. The columns give b at each user cap.

| Quota | One user | ≤ 2¹⁰ users | ≤ 2²⁰ users | ≤ 2³⁰ users | ≤ 2⁴⁰ users |
|---|---:|---:|---:|---:|---:|
| Automated | 159 | 155 | 151 | 147 | 144 |
| Standard | 159 | 154 | 148 | 144 | 140 |

Start with [FastTargets](Graft/FastTargets.lean) for the sparse-cache algorithm. For example, `Graft.Fast.single_p68` and `Graft.Fast.many_p68_40` are Relay's 159-bit and 144-bit statements. `fixed_p68` bounds key generation and verification, `signing_p68` bounds the cost of an adaptive signature, and `correct_p68` gives correctness. The table counts permutations on an accepting verification. Any input costs at most that many.

Use [Current](Graft/Current.lean), [Relay](Graft/Relay.lean) and [Wallet](Graft/Wallet.lean) to read these claims in the current model. For example, `Graft.Current.many_p67_40` is the last Automated column for Core. [CurrentModel](Graft/CurrentModel.lean) proves the equivalence with the earlier list-based budget interface used by the vendored library. From the package root, `python3 src/linkage.py` checks the public model text, numerical inputs, native constants and statement parameters.

The two rejection searches have a common high-probability limit for every input to a fixed profile. For Relay, 5,976,639 message trials and 1,430,412 WOTS trials, plus 228,708 fixed calls, give 7,635,759 permutations except with probability at most 2⁻¹⁶⁰. The comparison theorem also supplies the upstream failure function (q + 1) × 2⁻¹⁶⁰ at this same call limit. These bounds serve a different purpose from mean or median signing costs.

## Build

Use Elan with [lean-toolchain](lean-toolchain) and the pinned [dependency manifest](lake-manifest.json). From this directory run

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build Graft
python3 scripts/audit.py
```

The audit invokes Lean on the inventory, checks the exact set of declarations and permits only `propext`, `Classical.choice` and `Quot.sound` in their axiom dependencies. The numerical data are checked by kernel reduction. Single-worker compilation limits peak memory. The probability tables can be regenerated independently with `python3 src/regenerate.py` from the package root.

The scope is classical. The benchmarks, executable prototypes and aggregation guest have separate tests. No independent review or production deployment is implied.
