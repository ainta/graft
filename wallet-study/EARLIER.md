# Single-graph benchmarks

These experiments preceded the work on verifying two graphs in parallel. The parallel profiles reuse the same cache layouts and WOTS authentication method.

## Measurements on the same device

| Scheme | Signature | First signature from seed | Cache | Cached signing | Verification |
|---|---:|---:|---:|---:|---:|
| leanSPHINCS Standard | 6,772 B | 46.59 ms | 41,140 B | 5.87 ms | 69.0 µs |
| leanSPHINCS Automated | 6,772 B | Not measured | 41,943,020 B | 5.73 ms | 69.0 µs |
| **GRAFT 196** | **5,825 B** | **42.39 ms** | **823,766 B** | **6.54 ms** | **93.4 µs** |
| GRAFT 198 | 5,075 B | 62.85 ms | 730,582 B | 8.30 ms | 121.2 µs |
| GRAFT 200 | 5,825 B | 59.06 ms | 823,766 B | 6.04 ms | 93.4 µs |
| GRAFT 202 | 6,473 B | 50.89 ms | 886,230 B | 6.71 ms | 69.3 µs |

We measured key generation through the first signature with 25 seeds. We used 128 messages for cached signing and verification. All times are single-threaded medians from the same executable and Keccak implementation. Signing times include assembly in the app and exclude communication with a physical hardware wallet.

GRAFT 196 signatures are 947 bytes (14.0%) shorter than leanSPHINCS signatures. Starting from the seed saves about 4.2 ms with GRAFT 196. Once prepared, Standard uses a much smaller cache and verifies faster. **GRAFT 202** comes closest to Standard’s verification time. **GRAFT 198** saves 25.1% in signature size when bandwidth matters most. These measurements illustrate the trade-off between storage and computation in [Vitalik Buterin’s comparison](https://ethereum-magicians.org/t/notes-on-comparison-between-leansphincs-vs-bonsai-vs-shrincs/30776).

The original GRAFT-Wallet produces shorter signatures at 3,799 bytes. Generating a key and signing from scratch took about 15.81 million Keccak permutations on average. GRAFT 196 reduces this to about 638,000, making recovery faster. It also raises the target signing limit per key from 130,687 to 33,981,680.

## Growing the GRAFT 196 cache

| Public data retained | Extra storage | Time to sign |
|---|---:|---:|
| Seed only | 0 B | 42.39 ms |
| Public key and top tree | 21,462 B | 24.48 ms |
| One level of each middle tree | 823,766 B | 6.54 ms |
| All auxiliary data | 11,468,246 B | 6.00 ms |

Keeping just 32 nodes per middle tree reduces storage by 92.8% and adds about 0.55 ms per signature. Building the small cache from scratch took 1.73 seconds with 10 threads. The first signature took 42.39 ms without this preparation.

The top tree occupies 21,462 bytes. Cache sizes exclude the 40-byte public key. A wallet can add 1,567 bytes for each region it uses. If new messages select uniformly among 512 regions, expected storage after 100 signatures is about 164 KB. At that point the next message has only about an 18% chance of selecting a cached region, so the 6.54 ms signing time applies only occasionally.

## Signing device and wallet app

In GRAFT 196, the device derives 4,646 bytes from the seed and a 40-byte message. The app adds public authentication data to complete the 5,825-byte signature. The device never needs to sign a root supplied by the app. If the wallet loses its cache, it can regenerate the paths from the seed. A separate Python program recovered the same signature using only the public data and the device output.

## Raising the multi-user target to 159 bits

GRAFT 204, found in the Astra search, uses a 26-byte salt and a 29-layer graph at the same signing limit per key. We included it in a separate interleaved comparison using full caches. One executable ran 240 signing operations and 36 seed recoveries per profile in randomized order.

| Scheme | Signature | First signature from seed | Signing with full cache | Verification |
|---|---:|---:|---:|---:|
| leanSPHINCS Standard | 6,772 B | 46.86 ms | 5.98 ms | 72.2 µs |
| leanSPHINCS Automated | 6,772 B | Not measured | 5.84 ms | 72.2 µs |
| **GRAFT 204** | **6,353 B** | **40.14 ms** | **6.10 ms** | **97.9 µs** |
| GRAFT 205 | 6,353 B | 56.12 ms | 5.06 ms | 97.8 µs |
| GRAFT 206 | 5,867 B | 79.55 ms | 6.78 ms | 94.0 µs |
| GRAFT 208 | 5,300 B | 90.83 ms | 7.65 ms | 126.4 µs |
| GRAFT 209 | 6,110 B | 59.08 ms | 6.07 ms | 95.8 µs |

With 8 threads, GRAFT 204 took 3.74 ms to generate a key and another 1.79 seconds to prepare the full 11.49 MB cache. GRAFT 208 reduced signature size by 21.7% relative to leanSPHINCS at the cost of about 75% longer verification. Timings vary across runs even with identical code, so comparisons are most reliable within a table.

## Interpreting the security estimates

The targets are 33,981,680 signing requests per key, 159 bits for a single user and 144 bits for up to 2⁴⁰ users. Extending the GRAFT formula to three layers of authentication gives 159.681 and 144.454 bits for GRAFT 196. The multi-user estimates are 159.302 bits for GRAFT 204 and 159.428 bits for GRAFT 208. Each value is the negative base-two logarithm of the forgery probability coefficient in the classical ideal-permutation model.

**The new construction still needs a full security proof.** The Lean theorem for single-layer GRAFT does not cover three layers of WOTS authentication, 13-byte identifiers or public auxiliary data. Numerical calculations and implementation checks alone cannot establish security for these changes.

See [Methods](METHODS.md) for instructions to reproduce the measurements and calculations.
