# GRAFT-160 on Ethereum

[Wallet-Core](../../v3/lean/Graft/FastTargets.lean) uses 3,819 bytes and 391 Keccak-f permutations per verification. [leanSPHINCS Standard at 27c690a](https://github.com/ethereum/lean-sphincs/tree/27c690a43fef4df2077002ab50bbbd0fd5c79f49) uses 6,772 bytes and 920 permutations. Both profiles sign 40-byte messages with 40-byte public keys and allow 130,687 signing requests per target key.

## Wallets

| Processor | Scheme | Build from seed | Cached sign | Verify one | Verify 16 |
|:--|:--|--:|--:|--:|--:|
| Graviton4 | **GRAFT Wallet-Core** | 442.3 ms | 19.12 ms | 90.6 µs | 959.1 µs |
| Graviton4 | leanSPHINCS Standard | 22.1 ms | 12.08 ms | 152.8 µs | 2,128.5 µs |
| Graviton4 | GRAFT Wallet | 548.7 ms | 11.32 ms | 125.6 µs | 1,359.2 µs |
| Xeon 8488C | **GRAFT Wallet-Core** | 150.7 ms | 6.96 ms | 59.2 µs | 351.5 µs |
| Xeon 8488C | leanSPHINCS Standard | 7.4 ms | 4.01 ms | 71.2 µs | 737.7 µs |
| Xeon 8488C | GRAFT Wallet | 182.9 ms | 3.94 ms | 81.1 µs | 484.6 µs |

These [AWS measurements](simd/) use the same optimized hash functions on both sides. The seed build includes key generation and the public cache on four physical cores. Signing and verification use one core. Verify 16 checks 16 independent signatures under distinct keys. Wallet-Core adds 20 bytes to Wallet and removes 176 verification permutations.

[CSV measurements](simd/measurements/) · [Reproduction guide](REPRODUCE.md) · [Other signing limits](../../v3/README.md#measured-profiles)

### Earlier wallet experiments on an Apple M4 MacBook Air

The [one-worker wallet study](../../wallet-study/work/astra-standard/usage.json) timed the first signature from a seed, including tree construction. The AWS build column above stops before signing.

### Memory and software Keccak

In a separate [cold-start experiment](results/wallet.csv), each process started with a seed, built a temporary tree, signed one of three messages and checked its output against the published bytes. The table gives median process CPU time through signing and the largest process peak RSS recorded before the byte check. The computer ran other workloads. The CSV includes wall times.

| Profile | Native CPU | Native peak | Portable CPU | Portable peak |
|---|---:|---:|---:|---:|
| leanSPHINCS Standard | 161.237 | 156.262 | 150.522 | 141.468 |
| GRAFT Wallet | 173.263 | 158.649 | 140.641 | 111.525 |
| GRAFT Wallet-Core | 163.625 | 155.504 | 144.478 | 124.839 |

The native build uses paired Arm SHA-3 instructions. The portable build disables pairing and targets baseline Armv8-A. [The script](wallet.sh) checks the disassembly. RSS includes the process and allocator. A microcontroller's peak RAM and latency still need a board measurement.

## Signing beyond the quota

How quickly does the coverage term grow? We use the same experiment for all five rows. After the indicated number of signatures, draw an independent raw digest. Count the probability that it passes the profile's filter and that the previously revealed values cover the required few-time opening.

The entries are approximate **negative base-two logarithms of upper bounds on this probability**. Larger values mean a smaller bound. A fall of ten points multiplies the bound by about 1,024.

| Profile | 1× quota | 2× | 4× | 10× |
|---|---:|---:|---:|---:|
| **GRAFT Wallet-Core** | 163.625 | 155.504 | 144.478 | 124.839 |
| leanSPHINCS Standard | 161.237 | 156.262 | 150.522 | 141.468 |
| GRAFT Wallet | 173.263 | 158.649 | 140.641 | 111.525 |
| leanSPHINCS Automated | 159.352 | 155.497 | 151.133 | 144.379 |
| GRAFT Relay | 164.052 | 155.871 | 144.774 | 125.035 |

At the signing limit, Wallet-Core is 2.39 points above Standard. At twice the limit it falls 0.76 points below Standard. At ten times the limit the gap is 16.63 points. See [the discussion of signing lifetime](https://ethereum-magicians.org/t/notes-on-comparison-between-leansphincs-vs-bonsai-vs-shrincs/30776).

[The calculation](lifetime.py) averages over the binomial number of visits to a selected index. For FORS, after `s` visits the conditional mean is `(1 − (1023/1024)^s)^17`. Standard also requires a hit in the retained 1/1,024 of the index space. For GRAFT we count covered paths by the [first-moment recurrence](../../v3/reference/moments.py) and apply each profile's exact digest threshold. The [CSV](results/lifetime.csv) also reports a common second-moment upper bound on the maximum across 2⁴⁰ keys. That diagnostic can be looser than either scheme's specialized analysis.

These figures concern one term. The [Lean statements](../../v3/lean/AUDIT-SCOPE.md) bound strong forgery in the classical ideal-permutation model at the stated quotas. Their exponents are 159 for a single user and 140 (Standard) or 144 (Automated) for up to 2⁴⁰ users. The table supplies no forgery guarantee beyond those quotas.

## Direct verification in revm

The [EIP-8141 draft](https://github.com/ethereum/EIPs/blob/141441ed76dd195ed3cdf05a6897ddd6410df05f/EIPS/eip-8141.md#protocol-verifiers) assigns 21,200 gas to a **36-byte** leanSPHINCS key and **5,646-byte** signature. Neither 40-byte verifier below has a native price in that draft. We ran both as contracts.

The [original three-frame fixtures](../../v3/result/evm.json) gave floors of 457,056 gas for leanSPHINCS and 278,432 for Relay. They declare 105,000 gas for the proof and 12,000 for wallet approval. Those limits already exceed the draft's 100,000 public-mempool cap.

We signed [80 new fixtures](results/frames/) with smaller limits, since the signed message commits to them. Each transaction declares a contract proof, an 8,000-gas self-approval and a 20,000-gas sender frame. Approval ends the [validation prefix](https://eips.ethereum.org/EIPS/eip-8141#public-mempool). Only the first two limits count toward its execution cap.

| Contract | Median execution | Max + cold entry | Proof limit | Prefix limits | Three-frame floor |
|---|---:|---:|---:|---:|---:|
| leanSPHINCS Standard | 161.237 | 156.262 | 150.522 | 141.468 |
| GRAFT Wallet | 173.263 | 158.649 | 140.641 | 111.525 |
| GRAFT Wallet-Core | 163.625 | 155.504 | 144.478 | 124.839 |
| leanSPHINCS Automated | 159.352 | 155.497 | 151.133 | 144.379 |
| GRAFT Relay | 164.052 | 155.871 | 144.774 | 125.035 |

**One contract proof fits the modeled prefix for each row.** Even the cheapest execution among all 332 records used 51,654 gas, so two separate verifications exceed 100,000 before entry or approval. This answers the multisignature question for the tested single-signature contracts. A combined verifier would need a separate measurement.

* [Execution](results/fresh.csv) is the cost of the verifier bytecode over 16 valid signatures per row. We subtract an empty call with identical input before any transaction data floor. [revm 43.0.3](revm/Cargo.toml) agreed with all 192 original py-evm records, and we replayed 60 more distinct-key examples. The [replay](results/replay.csv) agreed across the Cancun, Osaka and Amsterdam settings.
* The maximum adds 3,000 for cold contract entry under [EIP-8038](https://eips.ethereum.org/EIPS/eip-8038). The 475 per-frame charge belongs to intrinsic gas. A proof frame pays its declared limit. The 8,000 approval allowance is a scenario input. We ran verifier calls offline. A client still has to execute wallet approval and apply the full admission rules.
* [Floor gas](results/budgets.csv) is 12,000 plus 64 times the sum of the three RLP-encoded frame lengths. It is compared with the ordinary gas calculation. Adding the floor to the execution column would double count costs. The new Relay proof limit takes one fewer encoded byte, saving another 64 gas.

## Aggregation in leanVM

The [experimental extension](leanvm-extension/) gives both label formats dedicated Keccak support. It includes a patch against a pinned leanVM revision and tests for the guest and verifier.
