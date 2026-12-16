# GRAFT-160 research log for a shared Standard and Automated verifier

## Initial design, pending numerical checks

* Reserve two disjoint integer intervals in a single message hash. Each interval contains an integer number of copies of all challenges for its mode. The verifier derives the path from the hash without a separate mode parameter or a profile bit in the key. The signer accepts only its own interval.
* Place Standard and Automated paths in separate parts of the top tree. At key generation build a real root for the selected side and derive a surrogate node from the seed for the other side. A signature on the other side would require a preimage matching the surrogate node. This argument needs an extension of the manuscript’s random-oracle analysis and remains unproved in Lean.
* The signer can avoid multiplying the 1/256 pruning probability by the message filter probability. For example, if each interval covers 1/8192 of the digest space, both intervals fit easily and either mode takes 8192 trials on average.
* For key generation we are considering two-layer WOTS authentication. Prepare only the top keys in advance and regenerate the selected bottom WOTS subtree when signing. This keeps the signature length and verifier independent of the number of active paths per mode.

This is an initial proposal. The entries below develop candidate parameters, numerical checks and reproduction steps.

## One address for occasional and automated signing

We relaxed the requirement of a fixed format. The public key contains a 19-byte prefix and a 162-bit root, obtained by hashing **two top-level WOTS tree roots** together. One side serves ordinary wallets and the other automated signing. Each top leaf always signs the same lower WOTS tree root. At the bottom, the two trees authenticate 2^15 and 2^23 Swift-style GRAFT graphs, respectively.

Address creation can defer the millions of automated leaves. The wallet can generate each subtree on first use and optionally cache the public data. Both modes keep the seed and account address unchanged. Switching modes requires no key rotation or on-chain registration. Separate hash addresses and domains distinguish the paths.

### Initial calculations

`python3 -B bank.py` reweights the saved integer moment vectors for Swift under the two quotas and computes the costs. This first candidate sets both top tree heights to 9.

| Metric | Ordinary wallet | Automated signing |
|---|---:|---:|
| Signature size | 4,512 B | 4,674 B |
| Verification permutations | 884 | 892 |
| Address creation, both modes combined | 653,312 | Same |
| Signing from the seed including address creation | 771,112 | 11,186,273 |
| Signing with the entire 42,966 B top tree cached | 117,800 | 10,532,961 |
| Signing with all levels cached | 76,969 | 79,970 |

Signing counts are expected permutations including filter trials, rounded up. Caching every lower level would require a large automated cache, so we will examine sparse storage. This design is separate from the disjoint-interval proposal. The table gives calculated work counts. Timings and a security proof for the new design remain open.

The filters use 8000 and 11000. At 2^40 users, the manuscript’s conservative two-moment formula bounds the filtered covered fractions by about 2^-140.738 and 2^-144.769, respectively. Using both modes together requires a definition of the target user’s quota.

## One signing limit for every key, with a choice of cache size

We now favor this design. Users can choose a signing volume after setting up their key. The wallet manages a single signing limit and a single path selection rule.

* Each key uses one set of graphs and one signing path. A 6 + 9 + 9 bit WOTS/Merkle hierarchy authenticates 2^24 graphs. The signer normally constructs only the selected 64-leaf bottom WOTS tree and signs its root with a middle WOTS key. The seed fixes the input at each position.
* Each of the 512 top leaves has **public auxiliary data** consisting of a middle tree and a fixed top WOTS signature. The wallet can generate a region on first use or prepare them all in advance. The device signs the lower part with the seed, its public key and the message. A helper can append the top path and signature. The device never needs to sign an externally supplied root with WOTS.
* The graph has height 4, 25 layers, 16 initial owners, chain lengths `(0,1,2,1|2)` and target sum 2. Exactly 8 words qualify. With 2^203 challenges and a filter of 2^12, bit extraction suffices for routing. WOTS uses 44 digits, with 7 chains of length 11, 37 of length 12 and a target sum of 193.

Run `python3 -B recompute.py --cross s9` and then `python3 -B -c "from universal import *; q=code(44,12,37,193); show(makeg('s9',4096),[(d,q) for d in (6,9,9)])"`. Top-level key generation takes 274,944 permutations. Signing takes an average of 638,252 from the seed or 85,266 with public data. Verification takes 910. The signature is 5,812 B. Preparing all public auxiliary data takes about 143 million permutations and 11,468,246 B. With a 5-bit bottom tree and heights 5+10+9, the mean falls to 68,082, storage grows to about 22.5 MB, and verification cost and signature size stay the same.

At 33,981,680 requests the **numerical conditions** give 159.681 bits for one user and 144.454 bits for 2^40 users. Extending the existing Lean results requires an adaptive random-oracle reduction for the new structure that covers disclosure of public auxiliary data. Implementation checks are next.

### First implementation measurements

Run `sh build.sh` followed, for example, by `build/wallet 181 64 8 1 15 build/181 0 > build/181.log`. The C++ code reuses the core, sponge and SIMD queue from the manuscript. The independent Python and PyCryptodome implementation verified 64 signatures for each of five profiles, 320 in total, with `../../.venv/bin/python3 -B independent.py 181 182 183 184 185`. It also regenerated the first signature for each profile from the seed.

The raw records are in `build/`. Assembly from public data matched seed recovery byte for byte. The verifier rejected changes to the message, key, signature, middle path, top signature and top path.

| ID | Bytes | Verification permutations | Initial key generation | Extra cache setup | Median signing with assembly | Median SIMD verification |
|---|---:|---:|---:|---:|---:|---:|
| 181 | 5,812 | 910 | 3.72 ms | 1.68 s | 5.86 ms | 93.2 µs |
| 182 | 5,812 | 910 | 3.26 ms | 3.51 s | 4.93 ms | 93.2 µs |
| 183 | 5,569 | 1,018 | 3.82 ms | 4.04 s | 5.12 ms | 100.5 µs |
| 184 | 5,062 | 1,327 | 4.89 ms | 2.48 s | 7.42 ms | 121.3 µs |
| 185 | 5,812 | 910 | 3.38 ms | 3.45 s | 5.22 ms | 93.3 µs |

These initial observations used an Apple M4 with 8 threads for preparation and 1 thread each for signing and verification. Key generation and cache preparation each have one observation. These profiles took longer to verify with SIMD than the 74 µs for leanSPHINCS in the manuscript. Signing times exclude database latency and network transfers.

## Signing without the public key

To avoid making the device recover its public key or trust an external root, split the 32-byte seed hash into a 19-byte prefix P and a 13-byte identifier I. Bind the top tree root Y with an additional hash, `X = H(role25(P) || I || Y)`. The message hash uses P in its address and takes I, a 40-byte message, a 24-byte salt and a counter. The public key remains `P || X`. The signature grows by 13 bytes to carry I. The verifier checks the final root X bound to I. The signer can compute the message hash before it knows X.

A device with the seed and message can now finish the lower part without receiving cached top data or key-generation output. A helper appends authentication data. The device can regenerate missing data from the seed. Fully offline signing without a usable cache still requires rebuilding the top tree. A seed-only **partial response** needs the remaining data to form an independently verifiable **complete signature**.

The idea also applies to single-layer GRAFT. In the random-oracle model, the analysis must allocate an additional U(U−1) / 2^256 to coincidences of the 256-bit pair (P,I) between users. Implementation checks are in progress.

### C++ measurements for the identifier variant (2026-12-15 03:01 UTC)

We used 80 messages for each of three public test seeds. The table reports medians of 3 observations for key generation and full public cache setup with 8 threads, and 240 observations for cached signing and verification with 1 thread. The device function receives only the seed and message. Its internal public root field is empty. Assembly runs in memory.

| ID | Signature (B) | Verification permutations | Keygen permutations | Mean from seed | Mean with public cache | Keygen (ms) | Setup (s) | Sign (ms) | SIMD (µs) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 196 | 5,825 | 911 | 274,945 | 638,253 | 85,267 | 3.29 | 1.75 | 6.05 | 93.55 |
| 197 | 6,351 | 743 | 239,617 | 805,171 | 83,862 | 3.16 | 3.09 | 5.87 | 71.43 |
| 198 | 5,075 | 1,328 | 432,129 | 980,115 | 114,354 | 5.03 | 2.65 | 7.55 | 121.57 |
| 202 | 6,473 | 713 | 225,793 | 762,733 | 82,930 | 2.80 | 2.91 | 5.87 | 69.61 |

The design requires device approval for a new message even when the host holds the public cache. Among profiles that offer the automated quota to ordinary wallets, 197 has attractive measured verification times. Profile 196 costs less to recover from the seed and uses less storage.

Run `sh bench.sh`, `python3 -B report.py` and `../../.venv/bin/python3 -B verify_batch.py`. The file `summary.json` contains integers, fractions and expected cache sizes. Profile 197 met numerical conditions corresponding to 159.6665 bits for one user and 144.4635 bits for 2^40 users. These numbers assume a mathematical proof that is still pending.

### Interleaved comparison in one executable

We ran `sh compare.sh` to measure leanSPHINCS and four candidates in a different order for each message. For each profile, `compare.json` contains 240 cached signing observations, 240 verification observations averaging 16 repetitions each, and 36 seed recoveries per thread setting. Only the top and middle trees use parallel processing in the 8-thread configuration.

| Profile | Keygen (ms) | Extra full cache setup (s) | Recovery and signing, 1 / 8 threads (ms) | Cached signing (ms) | Verification (µs) |
|---|---:|---:|---:|---:|---:|
| leanSPHINCS Standard | 8.38 | 0 | 46.96 / 14.40 | 5.99 | 69.63 |
| leanSPHINCS Automated | 8,568.85 | 0 | Not measured | 5.84 | 69.46 |
| 196 | 3.32 | 1.90 | 42.65 / 13.23 | 6.07 | 93.89 |
| 197 | 3.03 | 3.22 | 53.81 / 15.00 | 6.00 | 71.88 |
| 198 | 5.46 | 2.83 | 62.87 / 17.62 | 7.61 | 122.18 |
| 202 | 4.42 | 3.41 | 50.98 / 14.25 | 5.86 | 69.87 |

The medians describe this device. Profile 202 uses fewer verification permutations but its measured verification time is close to leanSPHINCS. Profile 196 recovers from the seed faster than Standard and has similar cached signing times. For profile 198 the device emits 3,998 bytes and the full signature occupies 5,075 bytes.

In `sh demo.sh` the device writes a partial signature before generating the public key. The independent `helper.py` assembles the full signature from the public key, message, partial signature and two public cache files. All four profiles matched the original seed-recovery signatures byte for byte and passed 52 modification and truncation checks. The file `build/batch-verified.log` records 960 Python verifications and 12 regenerated signatures.

### Estimates at different signing limits

`python3 -B lifetime.py` reweights the same moment vectors for different request limits. For profile 196 and 2^40 users, the original salt-guessing term gives 151.993 bits at 130,687 requests and 144.454 bits at 33,981,680. A tighter argument first accounts for duplicate (P,I) pairs and then charges a hidden-salt guess to just one user per query. This gives 159.685 and 144.462 bits. Extending the salt by 2 bytes gives 159.680 and 144.462 bits under the original argument.

## A numerical condition for 159 bits at 2^40 users

`python3 -B high.py` recomputes the manuscript’s conservative terms with a 26-byte salt, the (P,I) identifier and a quota of 33,981,680. It adds the eta terms of all three WOTS layers. This calculation needs no improvement to the per-user salt-guessing term. The following table gives the initial candidates.

| Graph | Height | Filter G | Signature (B) | Verification | With seed recovery | Cached signing | Estimate for 2^40 users |
|---|---:|---:|---:|---:|---:|---:|---:|
| s9 | 26 | 16,384 | 5,867 | 913 | 1,200,429 | 97,555 | 159.154 |
| s9x2 | 25 | 1,024 | 6,049 | 934 | 913,372 | 85,442 | 159.118 |
| s5x2 | 25 | 2,048 | 5,847 | 962 | 923,949 | 96,019 | 159.219 |

All three profiles have 9–10 bits at the top, 10 in the middle and 6 at the bottom. WOTS uses 44 digits with a target sum of 193. For example, s9 adds just two bits to the graph selection of 196. Adding 2 bytes to the salt reduces the aggregate guessing term from 2^-152 to 2^-168. Increasing the number of graphs by a factor of 4 sharply reduces coverage. Raising the top and middle tree heights by 1 bit each less than doubles the seed-recovery cost. These are numerical checks. The extended hierarchy still lacks a Lean theorem. Implementation checks are under way.

### Integer checks and benchmarks for the 159-bit multi-user candidates

**Profile 204** is the most useful candidate in this group. It uses a 26-byte salt, a 13-byte identifier I, heights 6+9+9, 2^24 graphs, 29 layers, 16 owners, chain lengths `0121|2`, target sum 2, 8 words and G=1024. WOTS uses 46 digits with 23 chains of length 10 and 23 of length 11, with target sum 179. Public key generation takes 256,001 permutations. The automated quota applies from the outset. Cache choice preserves the verification path and the quota.

| Profile | Signature (B) | Verification permutations | Mean from seed | Mean with cache | Full cache (MB) | Estimate for 2^40 users |
|---|---:|---:|---:|---:|---:|---:|
| 204 | 6,353 | 913 | 601,347 | 86,273 | 11.49 | 159.302 |
| 205 | 6,353 | 913 | 841,347 | 70,273 | 22.50 | 159.302 |
| 206 | 5,867 | 913 | 1,200,429 | 97,555 | 44.96 | 159.154 |
| 208 | 5,300 | 1,355 | 1,412,418 | 114,529 | 22.39 | 159.428 |
| 209 | 6,110 | 910 | 883,030 | 85,609 | 22.49 | 159.374 |

We checked the integer vectors from `../../.venv/bin/python3 -B proofcheck.py` using the alternative representation in `src/exact.py`. After recomputing the moment vectors and rounding up to multiples of 2^-200, profile 204 used 81.12% of the 159-bit budget. The file `rates.json` records numerators, denominators and failure costs. Formalization of the new random-oracle argument and the extended hierarchy remains open.

The script `sh highbench.sh` interleaves profiles in one executable. In `high.json`, profile 204 took 3.74 ms to generate a key, 40.14 ms for a complete signature from the seed with 1 thread or 12.91 ms with 8 threads for trees only, and 6.10 ms for cached signing. The corresponding times for leanSPHINCS Standard were 10.05 ms, 46.86 ms, 14.43 ms and 5.98 ms. SIMD verification for 204 took 97.90 µs compared with 72.16 µs for Standard. Preparing all auxiliary data added 1.79 seconds. Profile 205 signed in 5.06 ms with a prepared cache.

### Device memory and parallel verification

When regenerating profile 204 from the seed, the signer now reads successive 672-byte chunks of SHAKE output instead of storing all 155,904 bytes of guard inputs. A stack of height 9 replaces storage for all 1,023 Merkle subtree nodes. The signer writes siblings directly to the output. These buffer sizes exclude the rest of the program’s RAM. All 240 signatures matched those produced with the prepared cache. See `build/high-verified.log` for independent Python verification of 1,200 C++ signatures across all five profiles.

Sequential dependencies on the graph path slow down verification. We are testing two smaller independent graphs per index and reconstructing their paths in parallel. The two fractions are independent conditional on the number s of signatures at the index. Square each branch’s first and second moments for each s before averaging over the distribution of s. Squaring a global average would lose this dependence. The code for the experiment is in `parallel.py`.

### First parallel-path results

We added C++ and independent Python implementations that always open two independent paths, hash their roots together once under role 15 and pass the result to the bottom WOTS key. **Profile 216** uses the same WOTS parameters as the single-path profile 204. Two paths of 14 layers give 6,333-byte signatures, 907 verification permutations, 606,908 mean permutations from the seed and 91,834 with a cache. On the same 24 messages, median SIMD verification fell from 97.45 µs for 204 to 68.43 µs for 216.

**Profile 212** uses 50 WOTS digits. Its signatures occupy 6,576 bytes. Verification takes 841 permutations and initial key generation takes 225,793. Signing averages 543,017 from the seed or 88,259 with a cache. Its median verification time in the same preliminary run was 63.85 µs. An interleaved comparison with 240 messages per profile across 3 seeds is under way.

In `../../.venv/bin/python3 -B proofcheck.py --dual` all profiles from 212 through 219 met the conditional 159-bit inequality. The exponents range from 159.13 to 159.50. The exact inputs are in `dual-rates.json`. This calculation assumes independent branch coverage given the index’s visit count and an extension of the manuscript’s reduction to three WOTS layers. It takes products before averaging over visit counts.

### Interleaved parallel-path measurements

We ran `sh dualbench.sh` and `../../.venv/bin/python3 -B verify_batch.py --dual`. A separate Python implementation verified all 1,920 signatures for profiles 212–219 and regenerated 24 first signatures. The table reports medians from 240 interleaved observations per profile. Times are in ms except verification, which is in µs.

| Profile | Key generation | Extra full cache setup | From seed | Cached signing | Cached p95 | Verification |
|---|---:|---:|---:|---:|---:|---:|
| leanSPHINCS Standard | 8.71 | 0 | 47.08 | 5.94 | 6.61 | 69.94 |
| 204 | 3.20 | 1,673 | 40.22 | 6.05 | 7.31 | 97.34 |
| 212 | 3.05 | 1,559 | 36.97 | 6.18 | 7.74 | 64.30 |
| 213 | 3.04 | 1,565 | 39.01 | 7.62 | 9.43 | 58.23 |
| 215 | 5.90 | 6,139 | 65.52 | 4.81 | 6.23 | 64.51 |
| 216 | 3.33 | 1,668 | 40.48 | 6.33 | 7.75 | 68.78 |

`search_dual.py` computed approximate upper bounds for 10,578 local models and 293,261 graph combinations. We ran integer checks on promising profiles 220–227. The conditional estimates are in `low-rates.json`. We are also comparing signing with a fixed permutation count.

### Profile 225 as a wallet default

**Profile 225** improved on leanSPHINCS Standard in this run in all four measures, with a shorter signature and lower medians for seed recovery, cached signing and verification. It uses the same address with or without the top cache and targets 33,981,680 requests. Caching every top and middle node costs an additional 11,520,470 bytes. Standard builds a 41,140-byte cache during key generation, so the storage difference is substantial. Profile 225 can still produce a full signature without retaining any auxiliary data.

| Profile | Size (B) | Keygen (ms) | Extra setup (s) | From seed, 1 / 8 threads (ms) | Cached signing (ms) | p95 (ms) | Verification (µs) |
|---|---:|---:|---:|---:|---:|---:|---:|
| leanSPHINCS Standard | 6,772 | 10.94 | 0 | 48.62 / 15.73 | 6.65 | 8.44 | 75.56 |
| leanSPHINCS Automated | 6,772 | 8,782 | 0 | Not measured | 6.49 | 8.23 | 76.03 |
| 220 | 6,616 | 3.76 | 1.71 | 39.06 / 12.55 | 6.01 | 7.62 | 72.38 |
| 222 | 6,596 | 6.61 | 6.45 | 67.76 / 16.19 | 4.04 | 5.24 | 71.22 |
| 224 | 6,677 | 3.38 | 3.28 | 52.04 / 14.05 | 4.87 | 6.35 | 70.70 |
| 225 | 6,677 | 3.82 | 1.73 | 37.36 / 11.89 | 5.95 | 7.55 | 71.13 |
| 226 | 6,758 | 3.77 | 1.70 | 38.16 / 11.78 | 5.65 | 6.99 | 71.58 |

Profile 225 always opens two independent graphs together using `u=3, L=4, c=(0,1,1,1|2), e=2, N=7, r=15`. The index uses h=6+9+9 and G=1,024. WOTS uses 49 digits, with 5 chains of length 8 and 44 of length 9, and a target sum of 167. Initial key generation takes 231,937 permutations. Signing averages 76,634 with a cache and 542,119 from the seed. Verification takes 861. The conditional estimate for 2^40 users is 159.323 bits. These implementation results and moment calculations still require a security proof.

### Public cache compression and cost per user

For profile 225, store just the 512 public leaves of the top tree and the 512 public middle-tree leaves of each block at 162 bits each, plus the fixed top WOTS signatures. This takes **5,829,248 bytes**. Reconstructing both paths from the 10,368-byte top data and one 11,365-byte block takes 1,020 public hashes. With `compact.py 225` we generated a 1,361-byte auxiliary proof and combined it with a 5,316-byte device response. The result matched the original 6,677-byte signature byte for byte. It also passed 7 modification tests.

According to `cacheplans.py 225`, 100 distinct messages with independent random paths use an expected 90.9 blocks. Retaining the 21,462-byte top tree and adding blocks on first use requires 2.06 MB on average and about 291,298 permutations per signature including key generation. At 1,000 signatures this becomes 9.89 MB and about 179,516 permutations per signature.

After about 258 signatures a fully prepared public cache costs fewer cumulative permutations than regenerating everything from the seed each time. Building and keeping each block on demand takes at most the cumulative work of preparing every block in advance. Advance preparation keeps latency low for the first request and subsequent requests.

### Profiles without counters

For each message, feed 80 bytes of SHAKE256 output directly into mixed-radix path selection. For WOTS, reduce the Keccak-256 output modulo the number of fixed-sum words and use the remainder as a lexicographic rank. Decoding uses a public table that can be built without the hash input. The header then contains just a 26-byte salt and a 13-byte identifier, totaling 39 bytes.

`proofcheck.py --fixed` keeps a denominator of 2^672 for the product of the two graph moments and adds the coupling cost for path reduction bias. Profile 230 uses 6,742-byte signatures, 925 verification permutations, **exactly** 77,713 permutations for cached signing and 885,978 from the seed. Profile 231 has the same size with 895 verification permutations and 62,839 for cached signing. Fixed permutation counts give no guarantee about running time or side channels.

### Rebuilding a lost cache from public signatures

In profile 225 each middle-tree leaf forms a pair with its sibling. Verifying a previous signature recovers the middle WOTS public leaf it used. The signature already contains the sibling. If a new signature selects the same pair, use the required leaf and reuse the rest of the middle authentication path, the fixed top WOTS signature and the top path.

The archive needs only the high 18 bits of the new index and the public key to return a 1,361-byte auxiliary proof. The seed, new message and device response stay with the user. The query may reveal the index and the account to the archive.

We checked reuse of the same leaf and of the sibling in both directions with `sh history.sh 212 220 222 225 228 230`. For profile 225, public test messages 172 and 439 select middle leaves 247501 and 247500. In both directions the historical auxiliary proof and new device response reproduced the original signature exactly. With all n past signatures available and independent uniform paths, the probability of reuse is 1−(1−2^-17)^n. It is 0.760% at 1,000 signatures, 63.104% at 130,687 and 99.951% at 1,000,000. Reuse helps most when automated accounts recover a cache or replace a device. It rarely helps personal wallets that sign infrequently.
