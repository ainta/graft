# GRAFT wallet results

**One address can serve both occasional and automated signing.** With profile 225, users can defer the choice of signing volume until after key generation. They can keep only the seed, cache the regions they use or prepare public auxiliary data off the device. All three methods produce identical signatures.

[Signing cost calculator](COMPARE.html) · [Construction and assumptions](NOTES.md) · [Run data](usage.json) · [Verification records](evidence.json) · [Search log](PROGRESS.md)

**This is a research prototype.** We measured or calculated the sizes and times below. For 2⁴⁰ users and 33,981,680 requests to the final target key, the numerical check meets the 159-bit target if the paper’s reduction extends to this construction. The new construction has no Lean security proof, independent audit or concrete quantum security claim. We used only public test inputs.

## How the wallet works

- **Creating an address** takes 512 top-level WOTS leaves. The wallet can defer generating the lower graphs and middle trees. The seed is 32 bytes, the public key 40 bytes and the message 40 bytes.
- **Offline recovery** produces the public key and a complete signature from the seed and message alone. The single-threaded median was 36.52 ms. Retaining the 21,462-byte top tree brought the median to 21.12 ms even without a cached middle block.
- **Splitting work between a device and a host** lets the device send a 5,316-byte response derived from the seed and message. The host adds 1,361 bytes of public data to complete the 6,677-byte signature. The device never signs an externally supplied root with WOTS. If public data is missing, the trusted component holding the seed must generate it.
- **Switching to automated signing** takes one preparation pass over the 512 middle blocks. Preparing all blocks took about 1.52 seconds with 8 threads. Replacing the device or deleting its cache preserves the address. Signing requires no persistent counter update. Requests made on different devices count toward the same per-key limit.

## Measured costs

We ran the same C++ executable and Keccak implementation on one Apple M4 with three public test seeds and 80 messages per seed. We randomized the profile order for every message. Verification uses Arm SHA-3 instructions to process two independent paths or chains in parallel. All times are in ms except verification, which is in µs.

| Implementation | Signature (B) | Initial key generation | From seed, 1 thread | Cached signing | Cached p95 | Verification (µs) |
|---|---:|---:|---:|---:|---:|---:|
| leanSPHINCS Standard | 6,772 | 9.56 | 47.28 | 6.06 | 6.79 | 70.10 |
| Original GRAFT Wallet-Short | 2,928 | 174.05 | 1,023.41 | 35.01 | 41.78 | 72.22 |
| Original GRAFT Wallet | 3,799 | 199.15 | 1,061.99 | 6.08 | 7.11 | 71.25 |
| Original GRAFT Wallet-Core | 3,819 | 159.82 | 854.12 | 9.60 | 11.07 | 51.57 |
| **225** | **6,677** | **3.08** | **36.52** | **5.40** | **6.21** | **66.47** |

Key generation is the median of 3 runs with 8 threads and excludes optional preparation for 225. We timed 6 signatures from the seed including key generation, plus 240 cached signatures and 240 verifications per profile. Each verification observation averages 16 checks of the same signature. Load affected timings even on the same machine. The median cached signing time for 225 was 5.29 ms in [one interleaved run](fixed.json) and 5.95 ms in [another](low.json).

**Choosing a profile** depends on which cost matters most. Profile 225 saves 95 bytes relative to leanSPHINCS and adds 2,878 bytes relative to the original GRAFT Wallet. Wallet and Wallet-Short still have an advantage where bandwidth is expensive. Profile 225 merits further study for quick address creation, frequent seed recovery and long-term automation with one address. The three original wallet profiles and leanSPHINCS Standard target 130,687 requests per key.

### Changing storage within profile 225

| Public data retained | Storage (B) | Median signing | Mean permutations per signature |
|---|---:|---:|---:|
| None | 0 | 36.52 ms | 542,119 |
| Top tree only, new block on 1 thread | 21,462 | 21.12 ms | 310,183 |
| Top tree only, new block on 8 threads | 21,462 | 8.59 ms | 310,183 |
| All public leaves, packed | 5,829,248 | 5.59 ms | 77,654 |
| All tree levels | 11,520,470 | 5.44 ms | 76,634 |

We compared the last four rows on a separate set of 96 messages. Storage counts only serialized public data. The comparison excludes disk and communication delays, final verification by the host, seed storage and program memory. Packing leaves at 162 bits each adds 1,020 public hashes per signature. Once the per-key cache is ready, the host can work without the seed. Damaged public data can prevent assembly, so the host should verify the result against the public key before use.

**A wallet can cache each block on first use.** If new messages select blocks independently and uniformly, the expected number of distinct blocks after n signatures is `512 × (1 − (511/512)^n)`. Each block takes 22,459 bytes. After 100 signatures, the wallet holds about 90.9 blocks and uses 2.06 MB including the top tree. The mean cost including setup is about 291,298 permutations per signature.

Preparing a full cache in advance takes fewer cumulative permutations than recovering from the seed every time after about 258 signatures. Creating each block on demand and retaining it uses even fewer total permutations. Preparing everything up front avoids delays on cache misses. [Formulas and data](cacheplans.json)

**Streaming on small devices** replaces the 77,952-byte guard input array for one graph in profile 225 with successive 672-byte chunks of SHAKE output. A stack of height 9 and the output sibling nodes suffice for a 1,023-node Merkle tree. These figures describe individual buffers. Total RAM use and signing time on a physical hardware wallet remain unmeasured.

## Recovering public data from earlier signatures

Verifying an earlier signature recovers the middle WOTS public leaf it used. Its sibling is the first node of the authentication path. If the new request uses either leaf of the pair, the wallet selects the required leaf and reuses the authentication data above it. An archive can supply this auxiliary proof given the public key and the new middle index. The query reveals the account and index to the archive.

In profile 225, test messages 172 and 439 used middle leaves 247501 and 247500. In either direction, combining 1,361 bytes from the earlier public signature with the new device response reproduced the original signature byte for byte. Given the complete history of n distinct signed messages, the probability of reuse on the next request is `1 − (1 − 2⁻¹⁷)^n`. It reaches 0.76% after 1,000 signatures, 63.10% after 130,687 and 99.95% after 1,000,000. This can help an automated account recover a lost cache. Missing paths still require auxiliary data or the seed.

## Other profiles

Each number designates a separate experimental profile. The wallet can change cache layouts within a profile. Switching profiles changes the address.

| Profile | Use case | Signature (B) | Key generation | From seed | Cached | Verification | Full public cache |
|---|---|---:|---:|---:|---:|---:|---:|
| **225** | Seed recovery and automation | 6,677 | 231,937 | 542,119 | 76,634 | 861 | 11.52 MB |
| 222 | Frequent automated signing | 6,596 | 451,585 | 957,210 | 53,040 | 872 | 45.08 MB |
| 230 | Signing without retries | 6,742 | 269,313 | 885,978 | 77,713 | 925 | 22.54 MB |

Operation counts are in Keccak-f permutations. For 225 and 222, signing counts round up the expected work under the geometric distribution of filter trials. Profile 230 has fixed counts. In the run where 225 took 5.95 ms, 222 took 4.04 ms and required an additional 6.45 seconds for full preparation. In the run where 225 took 5.29 ms, 230 took 5.19 ms. Signing from the seed took 58.02 ms for 230 and 36.02 ms for 225. Profile 230 also needs a 231,336-byte public table of words shared across keys. Elapsed time varies even when the hash count is fixed.

## Verification and reproduction

Run the following commands from this directory with a C++17 compiler and Python with PyCryptodome installed. The default interpreter is `../../.venv/bin/python3`.

```sh
sh smoke.sh
sh scalar.sh
python3 -B cacheplans.py 225
```

`smoke.sh` checks the numerical formulas for 225 and 230, seed recovery, C++ signing, independent Python verification and signing, packed auxiliary data and reuse of earlier signatures. `scalar.sh` disables SIMD, enables UBSan and checks for identical bytes. See the [verification procedure](NOTES.md) for the full commands.

An independent Python implementation verified 6,960 C++ signatures across 29 profiles and regenerated 87 from the seed. All 2,112 streaming signatures matched the originals. We ran 600 tests involving changed or truncated auxiliary data, earlier signatures and incorrect indices, plus 2,144 index conversions for fixed-sum words. [Verification records and hashes](evidence.json)

For 2⁴⁰ users, the conditional estimate for profile 225 is 159.32 bits at 33,981,680 requests, 148.75 bits at twice that count and 131.33 bits at four times the count. These values describe a coefficient in a conservative probability bound. They do not measure the actual cost of forgery. See the [estimates by signing volume](overrun.json). The security reduction must cover upper-layer authentication and public auxiliary data before this design can be considered for use with real funds.
