# GRAFT

**Short stateless hash-based signatures via guarded sharing**

Sunghyeon Jo · QED

[Paper](https://github.com/ainta/graft/blob/eprint-v1/v3/output/pdf/GRAFT-160.pdf) · [LaTeX](https://github.com/ainta/graft/blob/eprint-v1/v3/paper/GRAFT-160.tex) · [Website](https://graftsig.org/) · [Code](v3/reference/) · [Lean proofs](v3/lean/) · [AWS measurements](experiments/ethereum160/simd/)

GRAFT authenticates a path through a graph of small Merkle trees. Several paths share a subtree. Hash chains on the incoming edges limit what an earlier signature reveals about another path.

**Wallet-Core** saves 2,953 bytes per signature and 529 Keccak-f permutations per verification compared with [leanSPHINCS-160 Standard](https://github.com/ethereum/lean-sphincs/tree/27c690a43fef4df2077002ab50bbbd0fd5c79f49). The signer spends more time building the key and signing. Wallet trades some verification speed for faster cached signing.

| Scheme | Signature | Verification permutations | Cached tree |
|:--|--:|--:|--:|
| **GRAFT Wallet-Core** | **3,819 B** | **391** | 49,140 B |
| leanSPHINCS Standard | 6,772 B | 920 | 41,140 B |
| GRAFT Wallet | 3,799 B | 567 | 49,140 B |

All three profiles use 40-byte public keys, 40-byte messages and a limit of 130,687 signing requests per target key.

## Native performance on AWS

| Processor | Scheme | Build from seed | Cached sign | Verify one | Verify 16 |
|:--|:--|--:|--:|--:|--:|
| Graviton4 | **GRAFT Wallet-Core** | 442.3 ms | 19.12 ms | 90.6 µs | 959.1 µs |
| Graviton4 | leanSPHINCS Standard | 22.1 ms | 12.08 ms | 152.8 µs | 2,128.5 µs |
| Graviton4 | GRAFT Wallet | 548.7 ms | 11.32 ms | 125.6 µs | 1,359.2 µs |
| Xeon 8488C | **GRAFT Wallet-Core** | 150.7 ms | 6.96 ms | 59.2 µs | 351.5 µs |
| Xeon 8488C | leanSPHINCS Standard | 7.4 ms | 4.01 ms | 71.2 µs | 737.7 µs |
| Xeon 8488C | GRAFT Wallet | 182.9 ms | 3.94 ms | 81.1 µs | 484.6 µs |

Times are medians on dedicated bare-metal hosts. Building the key and its public cache from a 32-byte seed used four physical cores. Signing and verification used one core. The last column is the total time for 16 independent signatures under 16 distinct keys. Both schemes use the same optimized Keccak routines.

[Run the benchmark](experiments/ethereum160/simd/) · [CSV data](experiments/ethereum160/simd/measurements/) · [Compiler and processor details](experiments/ethereum160/simd/README.md#reproduce) · [Contract verification in revm](experiments/ethereum160/#direct-verification-in-revm)

## Security and signing limits

For Wallet-Core, the [Lean theorems](v3/lean/Graft/FastTargets.lean) bound strong forgery by q/2¹⁵⁹ for one user and q/2¹⁴⁰ for up to 2⁴⁰ users in the classical ideal random permutation model. The multi-user work count adds all signing requests to the direct permutation calls and final verification. The proofs cover the mathematical byte-level scheme. They give no quantum bound or assurance about the compiled binaries. [Proof scope](v3/lean/AUDIT-SCOPE.md)

The coverage bound degrades faster beyond the signing limit. At ten times the limit, the negative base-two logarithm of the mean coverage bound is 124.84 for Wallet-Core and 141.47 for Standard. These numbers describe one term in the proof. [Calculation and assumptions](experiments/ethereum160/#signing-beyond-the-quota)

[Relay and other profiles](v3/) include a 3,981-byte signature for 33,981,680 signing requests. [Integer bounds](v3/result/bounds.json) · [Reproduce the tables](v3/paper/check_tables.py) · [Test vectors](v3/result/test-a/) · [Wallet study](wallet-study/) · [Experimental leanVM patch](experiments/ethereum160/leanvm-extension/)

The original GRAFT software is available under the [MIT license](LICENSE). See [attribution and third-party licenses](NOTICE.md). This is research software for public test inputs.

## Earlier experiments

The [original interactive site](GRAFT.html) and its [editable sources](website/) cover the earlier Ethereum, limited-use and long-lifetime profiles. The [GP3 experiments](experiments/) and [recorded aggregation proofs](measurements/leanvm/) accompany those measurements.

### Profiles

| Comparison | Signatures per key | Short | Fast signing | Fast verification |
| --- | ---: | ---: | ---: | ---: |
| Ethereum research | 32,610,000 | 2,460 B | Steady · 2,989 B | 2,989 B |
| SP 800-230 draft | 2²⁴ | 1,999 B | Swift · 2,405 B | 2,990 B |
| FIPS 205 lifetime | 2⁶⁴ | 3,985 B | Swift · 5,204 B | 5,781 B |

The comparison labels identify the use case and signing quota. The GRAFT profiles are experimental. Their security targets concern classical adversaries in an ideal-permutation model. NIST security categories require a separate assessment.

### Reproduce the earlier results

* [Parameters](website/downloads/parameters.csv) lists the nine primary profiles. [All measurements](measurements/benchmark-data.csv) include the comparators and alternative configurations.
* [Reference](reference) contains C++ implementations, independent Python verification, test vectors and the integer probability calculation.
* [Paired measurements](measurements/paired) contains all three rotated runs against SLH-DSA-SHAKE-128s and 128f on an Apple M4. Signing and key generation used ten workers. Verification ran on one core.
* [Lean proofs](lean) establish strong unforgeability and correctness for all three GRAFT-ETH profiles with canonical byte encodings. [Audit.lean](lean/Audit.lean) checks the axioms of 18 security, three correctness and three size theorems. The two other families have numerical analyses only.
* [Earlier papers](paper/archive) preserve the Prefix Guards manuscripts. They describe an earlier construction. The GRAFT-160 parameters are in [v3](v3/result/parameters.json).

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install pycryptodome
cd reference
python3 check.py
python3 verify_paired.py ../measurements/paired
python3 audit.py
```

See [reference/README.md](reference/README.md) for compiler flags and native benchmark commands. All included key and message fixtures use deterministic public test inputs. Keep this implementation out of production.
