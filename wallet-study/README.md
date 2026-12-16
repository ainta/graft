# One GRAFT key for wallets and automated signing

14 December 2026 · Apple M4 MacBook Air · Research implementation · [Signing cost calculator](COMPARE.html)

**A wallet can keep the same address as its signing volume grows.** With GRAFT 225, the seed alone is enough to produce the first signature. For frequently used accounts, the wallet app can speed up signing by caching public authentication paths. Adding or deleting the cache leaves every byte of the signature unchanged for a given seed and message.

[leanSPHINCS Standard and Automated](https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/Scheme/Spec.lean#L222-L265) share a signature format and a verifier. Standard generates 2¹⁰ of the 2²⁰ leaves in the top tree and uses placeholder nodes for the rest. Automated generates every leaf. That choice affects the public key. Within a GRAFT profile, changing the cache size preserves the public key, the signature and the signing limit. Different profile numbers still give different public keys.

## Comparison with GRAFT-Wallet

| Scheme | Signature | First signature from seed | Cached signing | Verification | Full cache |
|---|---:|---:|---:|---:|---:|
| leanSPHINCS Standard | 6,772 B | 47.3 ms | 6.06 ms | 70.1 µs | 41,140 B |
| GRAFT-Wallet | 3,799 B | 1,062.0 ms | 6.08 ms | 71.3 µs | 49,140 B |
| GRAFT-Wallet-Core | 3,819 B | 854.1 ms | 9.60 ms | 51.6 µs | 49,140 B |
| GRAFT 225 | 6,677 B | 36.5 ms | 5.40 ms | 66.5 µs | 11,520,470 B |

These are single-threaded medians from interleaved measurements on the same Apple M4. We measured the first signature from the seed 6 times and cached signing and verification 240 times each. The cached timings use each profile’s full cache. GRAFT 225 can generate a key and sign the first message without preparing that cache.

With a persistent cache, **GRAFT-Wallet** saves 2,878 bytes per signature over GRAFT 225. On a new device, **GRAFT 225** cuts the time from seed recovery to the first signature by about 97%. GRAFT-Wallet targets 130,687 signatures per key and GRAFT 225 targets 33,981,680. With only the seed and the 21,462-byte top tree, GRAFT 225 took 21.1 ms to sign.

## Public caches under 1 MB

| Scheme | Signature | App cache | Median signing | 95th percentile signing | Median verification |
|---|---:|---:|---:|---:|---:|
| leanSPHINCS Standard | 6,772 B | 41,140 B | 5.93 ms | 6.60 ms | 69.5 µs |
| **GRAFT 225** | **6,677 B** | **875,990 B** | **5.77 ms** | **6.41 ms** | **65.8 µs** |
| GRAFT 220 | 6,616 B | 865,238 B | 5.89 ms | 6.58 ms | 66.8 µs |
| GRAFT 216 | 6,333 B | 844,758 B | 6.84 ms | 8.30 ms | 68.8 µs |

We varied cache size in a separate experiment. One executable ran all profiles with 3 public test seeds and 80 messages per seed. For each message we randomized the order of the profiles and cache sizes. Signing and verification ran on one core. Signing times include assembly in the app. We did not measure communication with a physical hardware wallet.

Compared with Standard, GRAFT 225 saves 95 bytes per signature, 0.16 ms per signing operation and 3.8 µs per verification. It uses about 21 times as much storage in this configuration. For applications that give more weight to bandwidth in [Vitalik Buterin’s comparison of bandwidth and computation](https://ethereum-magicians.org/t/notes-on-comparison-between-leansphincs-vs-bonsai-vs-shrincs/30776), GRAFT 216 saves 439 bytes per signature.

## From the first signature to frequent signing

GRAFT 225 builds only the top tree at key generation. The first signature needs just the middle and bottom trees selected by the message. The wallet can build the remaining trees later.

**For repeated signing with the same key**, the wallet chooses how many public nodes to keep from each middle tree. Keeping fewer nodes means recomputing more of the tree at signing time.

| Data retained for GRAFT 225 | Cache size | Median signing |
|---|---:|---:|
| 16 nodes per middle tree and top-level authentication data | 703,958 B | 6.24 ms |
| 32 nodes per middle tree and top-level authentication data | 875,990 B | 5.77 ms |
| 64 nodes per middle tree and top-level authentication data | 1,220,054 B | 5.55 ms |
| All public authentication data | 11,520,470 B | 5.29 ms |

Keeping 32 nodes per tree uses 7.6% of the full cache and adds 0.48 ms per signature. Building this cache from scratch took 1.71 seconds with 10 threads. The device derives 5,397 bytes from the seed and message. The app adds public data from its cache to complete the 6,677-byte signature. An independent Python implementation assembled the same signature.

## Verification and security

GRAFT 225 verifies two graph paths of length 15 in parallel. It combines their roots and authenticates the result with three layers of WOTS signatures and Merkle paths. Verification takes 861 Keccak-f permutations, compared with 920 for [leanSPHINCS](https://github.com/ethereum/lean-sphincs/tree/27c690a43fef4df2077002ab50bbbd0fd5c79f49).

We assume 33,981,680 signing requests per key and up to 2⁴⁰ users. In the classical ideal-permutation model, the extended formula gives estimated security coefficients of 159.69 bits for one user and 159.32 bits for multiple users, expressed as negative base-two logarithms. Doubling the signing limit lowers the multi-user estimate to 148.75 bits. **GRAFT 225 still needs a full Lean proof.** It must cover three-layer authentication, joint disclosure along both paths and a security game that includes identifiers and the public cache.

[Astra report](work/astra-standard/RESULT.md) · [Methods and reproduction instructions](METHODS.md) · [First parallel-path experiment](DUAL.md) · [Single-graph experiments](EARLIER.md)
