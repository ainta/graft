# GRAFT-160 on Ethereum

GRAFT uses fewer bytes and less verifier gas in the contract tests. The official leanSPHINCS guest makes leanSPHINCS cheaper to aggregate in leanVM. Wallet recovery also favors leanSPHINCS.

We compare the [GRAFT-160 paper profiles](../../v3/) with [leanSPHINCS at 27c690a](https://github.com/ethereum/lean-sphincs/tree/27c690a43fef4df2077002ab50bbbd0fd5c79f49). Both use 40-byte public keys and 40-byte messages. All measurements here ran on an **Apple M4 MacBook Air**. [Reproduce the results](REPRODUCE.md).

## Wallets

A recovered wallet must rebuild its tree. That first signature costs much more than the next one. At 130,687 requests per key, Wallet saves 2,973 bytes per signature and takes roughly 22 times as long as Standard to sign from the seed.

| Profile | Signature | Stored tree | First sign from seed | Sign with tree | Verify permutations |
|---|---:|---:|---:|---:|---:|
| leanSPHINCS Standard | 6,772 B | 41,140 B | 47.3 ms | 6.06 ms | 920 |
| GRAFT Wallet | 3,799 B | 49,140 B | 1,062.0 ms | 6.08 ms | 567 |
| GRAFT Wallet-Core | 3,819 B | 49,140 B | 854.1 ms | 9.60 ms | 391 |

These are the original [one-worker wallet measurements](../../wallet-study/work/astra-standard/usage.json). Wallet-Core spends 20 more bytes to remove 176 verification permutations. For frequent signing, see the [Automated profiles](../../v3/README.md#measured-profiles), which allow 33,981,680 requests.

### Memory and software Keccak

In a separate [cold-start experiment](results/wallet.csv), each process started with a seed, built a temporary tree, signed one of three messages and checked its output against the published bytes. The table gives median process CPU time through signing and the largest process peak RSS recorded before the byte check. The computer ran other workloads. The CSV includes wall times.

| Profile | Native CPU | Native peak | Portable CPU | Portable peak |
|---|---:|---:|---:|---:|
| leanSPHINCS Standard | 97 ms | 1.53 MiB | 230 ms | 1.52 MiB |
| GRAFT Wallet | 1,799 ms | 2.52 MiB | 5,818 ms | 2.42 MiB |
| GRAFT Wallet-Core | 1,931 ms | 2.67 MiB | 5,157 ms | 2.64 MiB |

The native build uses paired Arm SHA-3 instructions. The portable build disables pairing and targets baseline Armv8-A. [The script](wallet.sh) checks the disassembly. RSS includes the process and allocator. A microcontroller's peak RAM and latency still need a board measurement.

## Signing beyond the quota

How quickly does the coverage term grow? We use the same experiment for all four rows. After the indicated number of signatures, draw an independent raw digest. Count the probability that it passes the profile's filter and that the previously revealed values cover the required few-time opening.

The entries are approximate **negative base-two logarithms of upper bounds on this probability**. Larger values mean a smaller bound. A fall of ten points multiplies the bound by about 1,024.

| Profile | 1× quota | 2× | 4× | 10× |
|---|---:|---:|---:|---:|
| leanSPHINCS Standard | 161.24 | 156.26 | 150.52 | 141.47 |
| GRAFT Wallet | 173.26 | 158.65 | 140.64 | 111.53 |
| leanSPHINCS Automated | 159.35 | 155.50 | 151.13 | 144.38 |
| GRAFT Relay | 164.05 | 155.87 | 144.77 | 125.04 |

At twice the quota the two Automated rows are close. At ten times the quota Relay's bound has lost 39.02 points and Automated's has lost 14.97. GRAFT's larger margin at the nominal limit disappears quickly. This is relevant to [the discussion of signing lifetime](https://ethereum-magicians.org/t/notes-on-comparison-between-leansphincs-vs-bonsai-vs-shrincs/30776).

[The calculation](lifetime.py) averages over the binomial number of visits to a selected index. For FORS, after `s` visits the conditional mean is `(1 − (1023/1024)^s)^17`. Standard also requires a hit in the retained 1/1,024 of the index space. For GRAFT we count covered paths by the [first-moment recurrence](../../v3/reference/moments.py) and apply each profile's exact digest threshold. The [CSV](results/lifetime.csv) also reports a common second-moment upper bound on the maximum across 2⁴⁰ keys. That diagnostic can be looser than either scheme's specialized analysis.

These figures concern one term. The [Lean statements](../../v3/lean/AUDIT-SCOPE.md) bound strong forgery in the classical ideal-permutation model at the stated quotas. Their exponents are 159 for a single user and 140 (Standard) or 144 (Automated) for up to 2⁴⁰ users. The table supplies no forgery guarantee beyond those quotas.

## Direct verification in revm

The [EIP-8141 draft](https://github.com/ethereum/EIPs/blob/141441ed76dd195ed3cdf05a6897ddd6410df05f/EIPS/eip-8141.md#protocol-verifiers) assigns 21,200 gas to a **36-byte** leanSPHINCS key and **5,646-byte** signature. Neither 40-byte verifier below has a native price in that draft. We ran both as contracts.

The [original three-frame fixtures](../../v3/result/evm.json) gave floors of 457,056 gas for leanSPHINCS and 278,432 for Relay. They declare 105,000 gas for the proof and 12,000 for wallet approval. Those limits already exceed the draft's 100,000 public-mempool cap.

We signed [80 new fixtures](results/frames/) with smaller limits, since the signed message commits to them. Each transaction declares a contract proof, an 8,000-gas self-approval and a 20,000-gas sender frame. Approval ends the [validation prefix](https://eips.ethereum.org/EIPS/eip-8141#public-mempool). Only the first two limits count toward its execution cap.

| Contract | Median execution | Max + cold entry | Proof limit | Prefix limits | Three-frame floor |
|---|---:|---:|---:|---:|---:|
| leanSPHINCS Standard | 88,367.5 | 91,468 | 92,000 | 100,000 | 457,056 |
| GRAFT Wallet | 71,672 | 74,702 | 75,000 | 83,000 | 266,784 |
| GRAFT Wallet-Core | 58,584 | 61,617 | 63,000 | 71,000 | 268,000 |
| leanSPHINCS Automated | 88,381 | 91,498 | 92,000 | 100,000 | 457,056 |
| GRAFT Relay | 59,961 | 62,991 | 64,000 | 72,000 | 278,368 |

**One contract proof fits the modeled prefix for each row.** Even the cheapest execution among all 332 records used 51,654 gas, so two separate verifications exceed 100,000 before entry or approval. This answers the multisignature question for the tested single-signature contracts. A combined verifier would need a separate measurement.

* [Execution](results/fresh.csv) is the cost of the verifier bytecode over 16 valid signatures per row. We subtract an empty call with identical input before any transaction data floor. [revm 43.0.3](revm/Cargo.toml) agreed with all 192 original py-evm records, and we replayed 60 more distinct-key examples. The [replay](results/replay.csv) agreed across the Cancun, Osaka and Amsterdam settings.
* The maximum adds 3,000 for cold contract entry under [EIP-8038](https://eips.ethereum.org/EIPS/eip-8038). The 475 per-frame charge belongs to intrinsic gas. A proof frame pays its declared limit. The 8,000 approval allowance is a scenario input. We ran verifier calls offline. A client still has to execute wallet approval and apply the full admission rules.
* [Floor gas](results/budgets.csv) is 12,000 plus 64 times the sum of the three RLP-encoded frame lengths. It is compared with the ordinary gas calculation. Adding the floor to the execution column would double count costs. The new Relay proof limit takes one fewer encoded byte, saving another 64 gas.

## Aggregation in leanVM

The [upstream guest at 114ddac](https://github.com/leanEthereum/leanVM/blob/114ddac89af0f329d947238fa72920d668d45f76/guests/lean_ethereum.py) has native packing for 20-byte leanSPHINCS values. We used that guest and its original hints unchanged for leanSPHINCS. We ported the GRAFT guest to the same VM and its full 40-byte key and message format. GRAFT uses 162-bit labels. It has to check the extra bits, repack values and decode mixed-radix challenges in guest code.

| Profile | Keys | Cycles/signature | Keccak rows/signature | Prove batch | Peak RSS | Proof bytes |
|---|---:|---:|---:|---:|---:|---:|
| leanSPHINCS Standard | 16 | 5,414 | 925.1 | 0.387 s | 447 MiB | 260,552 |
| GRAFT Wallet-Core | 16 | 84,806 | 392.1 | 1.260 s | 1,928 MiB | 347,448 |
| leanSPHINCS Automated | 1 | 21,977 | 932.0 | 0.101 s | 280 MiB | 273,104 |
| GRAFT Relay | 1 | 103,749 | 407.0 | 0.150 s | 386 MiB | 271,280 |
| leanSPHINCS Automated | 4 | 8,731 | 926.5 | 0.112 s | 290 MiB | 270,424 |
| GRAFT Relay | 4 | 90,750 | 401.5 | 0.308 s | 693 MiB | 280,088 |
| leanSPHINCS Automated | 16 | 5,415 | 925.1 | 0.323 s | 453 MiB | 261,352 |
| GRAFT Relay | 16 | 87,511 | 400.1 | 1.721 s | 1,940 MiB | 347,480 |

At 16 keys Relay used **56.8% fewer Keccak rows and 16.2 times as many VM cycles**. Its proof was 33% larger. The costs include the guest's statement and batch overhead. A one-key profile of Relay attributed 19,698 cycles to the five-byte shift helper and 19,592 to single-input chain steps.

[All 36 trials](results/official160.csv) used four prover workers, distinct keys and each profile's own [signed frame digests](../../v3/result/distinct/). For each size and profile we took the median of three processes. Each process warmed up once and timed three proofs. Peak RSS is the median of process peaks. Other workloads were active. For example, the 16-key Relay runs ranged from 1.24 to 4.23 seconds. The cycle and row counts repeated exactly. We checked the claims against each input and replayed each serialized proof in a fresh process. [Four 16-key proofs](results/proofs/) are included.

The [December 14 experiment](../../v3/result/distinct/summary.json) used two experimental guests and ten workers. A [four-worker rerun](results/leanvm.csv) also used those earlier guests. The previously reported 0.526 versus 2.858 seconds measured that pair. The upstream 20-byte comparison above reverses the ranking. The earlier [18-byte control](../../v3/result/legacy/b.log) belongs to a different signature format.

### What would aggregation cost on chain?

In [EIP-8288's gas accounting](https://github.com/ethereum/EIPs/blob/141441ed76dd195ed3cdf05a6897ddd6410df05f/EIPS/eip-8288.md#gas-accounting), each leanSPHINCS dependency contributes 3,000 gas to the verification frame. The draft also adds 30,000 per declared triple to both the intrinsic and floor calculations for the block's dependency proof. That addition is paid once. There is no GRAFT dependency price.

If two schemes had the same treatment, the signature-length difference would disappear from that fixed charge. An unaggregated Relay signature still saves 2,791 bytes in transit. [Gossip and aggregation policy](https://ethresear.ch/t/eip-8288-the-networking-side-of-recursive-aggregation/26263) determine which nodes receive raw signatures and which forward proofs. The leanVM table measures a single aggregation node. End-to-end network traffic and recursive aggregation require a network experiment.
