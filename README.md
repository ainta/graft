# GRAFT

Stateless hash-based signatures with guarded sharing. This private research repository contains the parameter sets, reproducible measurements, reference implementations and the website.

## Open the website

Download [GRAFT.html](GRAFT.html) and open the file locally. It contains the site, fonts, interactive tables and downloads. The editable version lives in [website](website).

To preview a checkout, run the following command from its root and open [localhost](http://127.0.0.1:4173/).

```sh
python3 -m http.server 4173 --bind 127.0.0.1 --directory website
```

## Profiles

| Comparison | Signatures per key | Short | Fast signing | Fast verification |
| --- | ---: | ---: | ---: | ---: |
| Ethereum research | 32,610,000 | 2,460 B | Steady · 2,989 B | 2,989 B |
| SP 800-230 draft | 2²⁴ | 1,999 B | Swift · 2,405 B | 2,990 B |
| FIPS 205 lifetime | 2⁶⁴ | 3,985 B | Swift · 5,204 B | 5,781 B |

The comparison labels identify the use case and signing quota. The GRAFT profiles are experimental. Their security targets concern classical adversaries in an ideal-permutation model. NIST security categories require a separate assessment.

## Reproduce the results

* [Parameters](website/downloads/parameters.csv) lists the nine primary profiles. [All measurements](measurements/benchmark-data.csv) include the comparators and alternative configurations.
* [Reference](reference) contains C++ implementations, independent Python verification, test vectors and the integer probability calculation.
* [Paired measurements](measurements/paired) contains all three rotated runs against SLH-DSA-SHAKE-128s and 128f on an Apple M4. Signing and key generation used ten workers. Verification ran on one core.
* [Lean proofs](lean) establish strong unforgeability and correctness for all three GRAFT-ETH profiles with canonical byte encodings. [Audit.lean](lean/Audit.lean) checks the axioms of 18 security, three correctness and three size theorems. The two other families have numerical analyses only.
* [Earlier papers](paper/archive) preserve the Prefix Guards manuscripts. They describe an earlier construction. Current parameters live in the reference code and website.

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
