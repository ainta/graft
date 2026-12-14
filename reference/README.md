# GRAFT reference implementation

A research snapshot for local testing. This code uses public deterministic test inputs. It has no side channel hardening. Do not use it to protect real keys.

## Check the public examples

Run the commands from the extracted directory. Python 3.10 or newer and PyCryptodome are required. Use an isolated environment.

    python3 -m pip install pycryptodome
    python3 check.py

The script verifies every example against its public key and tests rejection after changing the message or signature. The examples use 36 consecutive bytes starting at zero and an empty context. The numeric profile identifier is part of the hash domain.

## Reproduce native timings

The source requires C++17 and a little-endian platform. On Apple silicon, build the three families with the commands below. On x86 use -march=native in place of -mcpu=native. All invocations use deterministic public seeds and save only the test outputs.

    c++ -O3 -mcpu=native -pthread -std=c++17 -DGS_WIDE=1 ethereum/gs.cpp -o gp3
    ./gp3 bench 20 10 10 40 40 steady
    c++ -O3 -mcpu=native -pthread -std=c++17 limited/gs.cpp -o gp2
    ./gp2 bench 11 10 10 32 10 short
    c++ -O3 -mcpu=native -pthread -std=c++17 full/gs.cpp -o gp4
    ./gp4 bench 41 10 10 40 20 fullshort

The 2^64 benchmark runs three rounds with a different order in each. The same Apple ARM SHA-3 code processes pairs of public chains in both GRAFT and SLH-DSA. Run the two commands below after compiling gp4. The output folder must be new.

    c++ -O3 -mcpu=native -pthread -std=c++17 full/slh.cpp -o slh
    python3 full/paired.py timings ./gp4 ./slh

For the 128s known-answer check, run ./slh acvp 10 full/acvp.txt. For a cross-check over fixed public inputs, python3 verify_paired.py timings verifies all GRAFT messages and the first signature of each SLH-DSA set. No secret input is required.

## Numerical checks

    python3 audit.py

The nine primary profiles are checked using exact integers, rational arithmetic and directed rounding. Run one profile at a time with python3 audit.py 41. The audit checks numerical assumptions of the research reductions. It does not prove that the implementation realizes those reductions. GP2 uses its separate limited-use accounting. GP3 and GP4 add the structural and encoding terms, charge ordered user pairs and include an ideal-permutation transfer estimate. The 2^64 GP4 per-tier code uses the minimum one-time word population and the maximum per-query encoding term over all tiers. The experiment includes the signing request quota analytically. The throughput sample is 40 messages per run.

## Reading the timings

The benchmark arguments are profile number, key generation workers, signing workers, messages, verification repetitions and output stem. Verification is single-threaded. Each run reports elapsed seconds and permutation counts. The key generation timer includes cache construction. Signing uses that cache.

The slow, readable Python verifier and the C++ signer and verifier are independent implementations. The Python key generation methods in reference.py implement GP2 only. For GP3 and GP4 use the C++ implementation for signing and the public verifier in check.py for cross-checks.

## Profiles

- GRAFT-ETH-Short uses GP3 profile 17, GS_WIDE=1.
- GRAFT-ETH-Steady uses GP3 profile 20, GS_WIDE=1.
- GRAFT-ETH-Verify uses GP3 profile 15, GS_WIDE=1.
- GRAFT-ETH-Swift uses GP3 profile 18, GS_WIDE=1.
- GRAFT-ETH-Steady-21 uses GP3 profile 21, GS_WIDE=1.
- GRAFT-ETH-Verify-B uses GP3 profile 16, GS_WIDE=1.
- GRAFT-ETH-Verify-C uses GP3 profile 19, GS_WIDE=1.
- GRAFT-24-Short uses GP2 profile 11, GS_WIDE=0.
- GRAFT-24-Compact uses GP2 profile 10, GS_WIDE=0.
- GRAFT-24-Swift uses GP2 profile 9, GS_WIDE=0.
- GRAFT-24-Verify uses GP2 profile 12, GS_WIDE=0.
- GRAFT-24-Strong uses GP2 profile 14, GS_WIDE=1.
- GRAFT-64-Short uses GP4 profile 41, GS_WIDE=0.
- GRAFT-64-Swift uses GP4 profile 36, GS_WIDE=0.
- GRAFT-64-Verify uses GP4 profile 37, GS_WIDE=0.

To build the alternative height split in profile 21 use the additional option -DGP_PARAMS='"shift.inc"' with the GP3 build command. The full-lifetime experiments use a separate GP4 domain. None of these profiles is a NIST or Ethereum standard.
