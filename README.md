# GRAFT

Sunghyeon Jo · QED

GRAFT is a stateless hash-based signature scheme. Multiple paths through a graph share hash values, reducing the information needed to authenticate a message.

[Paper (PDF)](v3/output/pdf/GRAFT-160.pdf) · [LaTeX](v3/paper/GRAFT-160.tex) · [Homepage](site/) · [GRAFT-160](v3/) · [Lean proofs](v3/lean/) · [Wallet study](wallet-study/)

## GRAFT-160

The [14 December 2026 snapshot](v3/README.md) compares ten GRAFT profiles with leanSPHINCS using 40-byte public keys and messages. Relay signatures are 3,981 bytes and require 399 Keccak-f permutations to verify. The leanSPHINCS Automated comparison uses 6,772 bytes and 920 permutations.

| Material | Source | Download |
|---|---|---|
| Manuscript | [TeX](v3/paper/GRAFT-160.tex) | [PDF](v3/output/pdf/GRAFT-160.pdf) · [TeX ZIP](v3/output/GRAFT-160-TeX.zip) |
| Implementation | [Python](v3/reference/) · [C++](v3/native/) | [Code](site/downloads/GRAFT-160-code.zip) · [Test vectors](site/downloads/GRAFT-160-vectors.zip) |
| Formal results | [Lean statements](v3/lean/Graft/FastTargets.lean) · [Scope](v3/lean/AUDIT-SCOPE.md) | [Lean ZIP](v3/output/GRAFT-160-Lean.zip) |
| Parameters and benchmarks | [Results](v3/result/) · [Reproduction guide](v3/REPRODUCE.md) | [Full snapshot](v3/output/GRAFT-160-research.zip) · [Interactive comparison](v3/output/GRAFT-160.html) |
| Wallet experiments | [Report](wallet-study/README.md) · [Methods](wallet-study/METHODS.md) | [Study ZIP](v3/output/GRAFT-wallet-study.zip) · [Calculator](wallet-study/COMPARE.html) |

The [wallet study](wallet-study/) examines how the same key can support different cache sizes. Its follow-up candidates, including 225, are outside the paper’s ten Lean profiles.

To preview the [homepage](site/) at [127.0.0.1:4174](http://127.0.0.1:4174/), run this command from the repository root.

```sh
python3 -m http.server 4174 --bind 127.0.0.1 --directory site
```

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
