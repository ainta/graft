# First comparison of GRAFT profiles with two graphs

## Signing and verification

| Scheme | Signature | First signature from seed | Signing with full cache | Verification | Verification permutations |
|---|---:|---:|---:|---:|---:|
| leanSPHINCS Standard | 6,772 B | 47.08 ms | 5.94 ms | 69.9 µs | 920 |
| leanSPHINCS Automated | 6,772 B | Not measured | 5.77 ms | 69.5 µs | 920 |
| GRAFT 212 | 6,576 B | 36.97 ms | 6.18 ms | 64.3 µs | 841 |
| GRAFT 215 | 6,596 B | 65.52 ms | 4.81 ms | 64.5 µs | 842 |
| **GRAFT 216** | **6,333 B** | **40.48 ms** | **6.33 ms** | **68.8 µs** | **907** |
| GRAFT 217 | 6,009 B | 43.59 ms | 7.21 ms | 73.5 µs | 979 |

We ran all profiles in one executable in randomized order. The table gives single-threaded medians for 36 runs of key generation through the first signature and 240 runs each of repeated signing and verification. Messages and public keys are both 40 bytes. We excluded communication between a physical hardware wallet and the app.

**GRAFT 216** offered a good balance between signature size and verification time. Its signatures are 439 bytes (6.5%) shorter than Standard’s. The first signature after seed recovery was about 6.6 ms faster. Verification times were similar, and signing with a prepared key took about 0.4 ms longer. Where bandwidth carries more weight in [Vitalik Buterin’s comparison of bandwidth and computation](https://ethereum-magicians.org/t/notes-on-comparison-between-leansphincs-vs-bonsai-vs-shrincs/30776), GRAFT 217 saves 763 bytes (11.3%). GRAFT 215 signs quickly enough to be attractive for automated use, with a full cache of about 45.1 MB.

## How cache size affects GRAFT 216

| Data kept by the app | Storage | Time per signature |
|---|---:|---:|
| Seed only | 0 B | 40.67 ms |
| Top tree | 21,462 B | 23.90 ms |
| Top tree, 32 nodes per middle tree and authentication signatures | 844,758 B | 6.87 ms |
| All public authentication data | 11,489,238 B | 6.32 ms |

We measured these cache layouts separately. Keeping 7.4% of the full cache added 0.55 ms per signature. Building the smaller cache from scratch took about 1.69 seconds with 10 threads. In the same experiment, leanSPHINCS Standard signed in 5.95 ms with 41,140 bytes of storage. That storage difference matters on small devices that sign frequently.

A device with just the seed and message can produce the full signature or send 5,114 bytes to the app. In the latter case the app adds public data to complete the 6,333-byte signature. A separate Python program reconstructed the same signature. Streaming the trees and SHAKE output reduced peak live heap allocation on the signer from 104,473 to 19,874 bytes. These figures exclude stack and system memory.

## Verification time and security estimates

GRAFT 216 verifies two graph paths of length 14 in parallel on one core. GRAFT 204 uses the same WOTS parameters with a single path. The permutation count fell only from 913 to 907, but overlapping independent operations cut verification time by about 29%, from 97.3 µs to 68.8 µs.

At 33,981,680 signing requests per key and up to 2⁴⁰ users, both the single-user and multi-user coefficients for GRAFT 216 met the 159-bit target under the extended formula. **This is a numerical check.** A full Lean proof for the new construction still needs to cover three layers of WOTS authentication, the joint disclosure probability for two graphs, identifiers and public auxiliary data.

[Methods and reproduction instructions](METHODS.md) · [Single-graph experiments](EARLIER.md)
