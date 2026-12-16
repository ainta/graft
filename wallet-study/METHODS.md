# Methods and reproduction instructions

We use [ethereum/lean-sphincs at 27c690a](https://github.com/ethereum/lean-sphincs/tree/27c690a43fef4df2077002ab50bbbd0fd5c79f49) as the baseline. Input lengths match the [reference specification](https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/Scheme/Spec.lean). Public keys and messages are 40 bytes each. Test seeds are 32 bytes. We use Keccak-256 for public hashing and SHAKE256 for secret expansion. Signature sizes exclude the public key and message.

## Quick start

Run these commands from the extracted directory with Python 3.11 or later. The checker uses a temporary copy to verify checksums, tables, public examples and the numerical inequalities for GRAFT 225. It leaves the original files intact.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
export PYTHON="$(command -v python3)"
python3 -B verify_study.py
```

With a C++17 compiler, add `--native` to the last command to reproduce signing, verification and path assembly. Run the detailed benchmarks below in a separate copy because they can overwrite the original logs.

A separate Python implementation verified all 6,960 signatures from the 29 Astra candidates, 240 per candidate. It regenerated 87 signatures from the seed, one for the first message of each candidate and seed pair. To check the integer calculations for all candidates, run `python3 -B replay.py` in `work/astra-standard`.

## Cost calculator

Open `COMPARE.html` at the root of the extracted archive in a browser. It works offline. The calculator reports expected work in permutations and measured times in ms or µs. For GRAFT 225, retaining 32 nodes per region adds 7,277 permutations. We measured that difference by signing the same messages with each cache layout.

When the wallet caches only the regions it uses, we assume it extracts the public data while signing the first message in each region. The table divides expected cumulative work by the selected number of signatures. It excludes the time to read and write cached regions.

## Wallets with varying signing frequency

The first table in the [overview](README.md) uses measurements from a single run in `work/astra-standard/usage.json`. Profiles 71, 72 and 77 correspond to Wallet-Short, Wallet and Wallet-Core. Building their top trees is expensive, so the first-signature benchmark used two messages for each of 3 public test seeds. We measured 240 repeated signatures and verifications per profile, averaging 16 verifications per signature. We also checked that switching cache layouts produced the same signatures as the full cache for 96 distinct messages.

With only the top tree cached, GRAFT 225 built the middle tree and signed in 21.12 ms on 1 thread or 8.59 ms on up to 8 threads. Retaining the leaves of the top and middle trees took 5,829,248 bytes and brought signing time to 5.59 ms. In `work/astra-standard`, run `python3 -B usage.py` to inspect the results or `sh usage.sh` to repeat the measurements.

The second and third tables use 3,120 records from `work/standard/interleave/timings.csv`. For each of 3 public test seeds and 80 messages per seed, we ran 13 configurations in random order. One was leanSPHINCS Standard. The other twelve combined profiles 216, 220 and 225 with four cache sizes each. All signing and verification ran on one thread. We timed assembly once per signature and averaged 4 verifications. The 95th percentile is the 228th value among 240 observations sorted in ascending order.

We compared all 2,880 GRAFT signatures with 720 records from an independent run. The 2,880 operations include fresh signing runs on the same messages with different cache sizes.

With 32 nodes per middle tree, the median ratios of signing time for GRAFT 225 to Standard on matching seeds and messages were 0.973, 0.972 and 0.974 across the three seeds. Small differences may change with the hardware or compiler. In a separate run on the same machine with background activity and a fixed execution order, the times across 128 messages were 7.58 ms and 7.59 ms. We retained those results in `work/standard/low/runs`. The experiment excludes hardware wallet communication, power consumption and timing leakage.

The larger first-signature experiment in `work/astra-standard/low.json` gave single-threaded medians of 37.36 ms for GRAFT 225 and 48.62 ms for Standard. We used the same 3 public test seeds with 12 messages each. Each measurement started with a fresh signer and no cache and ran from key generation through signature assembly. With 8 threads, key generation alone took 3.82 ms for GRAFT 225 and 10.94 ms for Standard. The first signature from the seed took 11.89 ms and 15.73 ms, respectively. Repeated signing and verification still used one thread.

GRAFT 225 has authentication trees of heights 6, 9 and 9 from bottom to top. Each of the two 15-step paths uses 78 labels. The salt, counter and identifier occupy 55 bytes. The two paths, three 49-digit WOTS signatures and 24 Merkle authentication nodes use 162-bit labels, giving 55 + ⌈(156 + 147 + 24) × 162 / 8⌉ = 6,677 bytes.

If the app retains w nodes per middle tree, it stores 21,462 + 512 × (4 + ⌈49 × 162 / 8⌉ + 21w) bytes. With a partial cache, the app combines the public nodes of the middle tree and appends the final authentication path. The storage figure is the serialized size of one configuration. The benchmark kept several configurations in memory for comparison.

A wallet can start with the 21,462-byte top tree and add 1,669 bytes for each region it uses. If distinct messages select paths independently and uniformly, the expected number of cached regions after n signatures is 512 × (1 − (511/512)ⁿ). Expected storage reaches about 173 KB after 100 signatures and 755 KB after 1,000. The corresponding probabilities of a cache hit on the next signature are 17.8% and 85.8%. These estimates describe a cache that grows with use. The 5.77 ms measurement in the overview assumes all 512 regions are ready.

Another option is to pack all leaves of the middle and top trees at 162 bits each, as in Astra’s `compact.py`. For GRAFT 225, this requires 5,829,248 bytes of storage and a 5,316-byte device response. The app performs 1,020 additional permutations to reconstruct the public paths. The final signature is identical to the one obtained with the 875,990-byte cache, where the device recomputes part of the middle tree. `cacheplans.py` also covers storing entire middle trees.

The expected cost for GRAFT 225 is about 542,119 permutations from the seed or 76,634 with the full cache. Verification takes 861 permutations. The conditional multi-user estimate of 159.323 bits comes from `work/astra-standard/low-rates.json`. We checked integer inequalities for the proposed single-user and multi-user formulas with up to 2⁴⁰ users. The table excludes the preliminary floating-point search estimates.

After setting up Python as above, run these commands from the root of the extracted archive.

```sh
cd work/standard
python3 -B matched.py
python3 -B interleave/report.py
python3 -B low/assess.py
cd ../astra-standard
python3 -B compare.py --low
python3 -B proofcheck.py --low
python3 -B verify_batch.py --low
```

To repeat the interleaved measurements, run `sh build.sh`, `./sample > timings.csv` and `python3 -B report.py` in that order in `work/standard/interleave`. For the first-signature benchmark, run `sh lowbench.sh` in `work/astra-standard`. To time construction of the small cache from scratch, run `sh build.sh`, `./compare 25 128 220 222 225 > runs/records.csv` and `./stream 10 3 220 225 > runs/provision.csv` in `work/standard/low`.

## Other signing limits and path selection rules

`work/astra-standard/overrun.py` recalculates the first and second moments of path disclosure and the binomial tail bound as the request count changes. At 33,981,680 requests, the single-user and multi-user estimates for GRAFT 225 are 159.687 and 159.323 bits. With the same number of users and 67,963,360 requests, they are 159.687 and 148.749 bits. A change in the bound does not directly measure a change in the cost of forgery.

We also tested profiles 228–235, which remove retries from message processing and WOTS encoding. GRAFT 230 has a 6,742-byte signature and takes 925 permutations to verify. Signing costs exactly 77,713 permutations with the full cache and 885,978 from the seed. Elapsed time depends on the device. In this run, the first signature and a fully cached signature took 58.02 ms and 5.19 ms for GRAFT 230, compared with 36.02 ms and 5.29 ms for GRAFT 225. These profiles change the rule for selecting public paths and the lookup table for indexing WOTS words. To check them, run `python3 -B compare.py --fixed`, `python3 -B proofcheck.py --fixed` and `python3 -B verify_batch.py --fixed` in `work/astra-standard`.

We tested reusing public paths from earlier signatures. For GRAFT 225, if a verified signature points to the same middle-tree leaf as the new message or to its sibling, the app can recover 1,361 bytes of auxiliary data from it. The device still has to sign the new message. Given independent, uniform path selection and a complete history of n signatures, the probability that the next request can reuse a path is 1 − (1 − 2⁻¹⁷)ⁿ. This is 0.76% after 1,000 signatures and 63.1% after 130,687. The cache tables exclude the cost of storing and searching this history. Run `python3 -B history.py 225` in `work/astra-standard` to replay the public example.

## First parallel-path experiment

The first table in the [parallel-path report](DUAL.md) comes from `work/astra-standard/dual.json` and `build/dual-{0,37,93}.csv`. Profile 0 is Automated and 1 is Standard. The same executable signed 80 messages for each of 3 public test seeds, randomizing the profile order for every message. The verification figure is the median of 240 per-signature means, each based on 16 verifications. Seed recovery and first signing used 12 messages per seed.

The main measurements used one thread. Cache preparation and the separate parallel key-generation benchmark used up to 8 threads. An independent Python program verified 240 signatures for each of 8 profiles and regenerated 24 signatures from their seeds, one for the first message of each profile and seed pair. The raw signatures are in `build/*.raw`.

GRAFT 216 assigns two independent paths to a single graph index. One hash combines their roots to form the input to the bottom WOTS key. The authentication trees have heights 6, 9 and 9 from bottom to top. The signature contains a 55-byte header and 310 labels of 162 bits each. The graphs contribute 148 labels, the three WOTS signatures contribute 46 each, and the Merkle paths contribute 24. The size is 55 + ⌈310 × 162 / 8⌉ = 6,333 bytes. We measured 907 Keccak-f permutations for verification.

Let s be the number of previous signatures at the shared index. Assuming independent path coverage conditional on s, we square each of the first and second moments for one path and then average over the distribution of s. Averaging first would lose the dependence introduced by the shared index. We checked the arithmetic independently in `parallel.py` and `proofcheck.py --dual`. In `dual-rates.json`, the negative base-two logarithm of the multi-user coefficient for GRAFT 216 is about 159.130. The reduction still needs to account for adaptive signing queries and disclosure of auxiliary data.

The second table comes from the experiment in `work/standard/dual` with 25 seeds and 128 messages. Storing 32 nodes from one middle tree and one top-level WOTS signature takes 32 × 21 + ⌈46 × 162 / 8⌉ + 4 = 1,608 bytes. The total is 21,462 + 512 × 1,608 = 844,758 bytes, excluding the 40-byte public key.

We timed assembly after preparing all 512 middle trees separately from preparation from scratch. The preparation time is the median of 3 runs with 10 threads and some background activity. We followed the general cache procedure below with profiles 212, 216 and 217 in place of 196. Across the three profiles, 48 signatures matched byte for byte across cache implementations. For each profile we repeated the `heap.cpp` measurement described below on a device holding only the seed.

After setting up Python, verify the archive’s integrity and run these commands from its root. Use a separate copy for new measurements.

```sh
cd work/astra-standard
python3 -B compare.py --dual
python3 -B proofcheck.py --dual
python3 -B verify_batch.py --dual
cd ../standard/dual
python3 -B assess.py
```

Run `sh dualbench.sh` in `work/astra-standard` to repeat the benchmark. To reproduce the small-cache experiment, start in `work/standard/dual`.

```sh
sh build.sh
./compare 25 128 212 216 217 > runs/records.csv
./stream 10 3 212 216 217 > runs/provision.csv
python3 -B assess.py
cd ..
sh heap.sh 4 --dual
```

## Single-graph profiles and the general cache benchmark

We measured the first table in the [single-graph report](EARLIER.md) in `work/standard/portable` on an Apple M4 with Apple Clang 17, C++17 and `-O3 -mcpu=native -DNDEBUG`. Both verifiers used the same hash implementation and processed independent hash chains within each signature in pairs. We checked the output of the local C++ port of leanSPHINCS with Ethereum’s Python reference verifier.

- **From the seed.** We timed key generation through the first signature in memory for 25 distinct public test seeds, starting with an empty cache each time. The `first_us` field of each `seed` row records this time. We built trees with 1 or up to 10 threads and ran the remaining signing steps with 1 thread. The report uses the single-threaded results.
- **Repeated signing.** We signed 128 distinct 40-byte messages under the same test key. For GRAFT, we alternated which cache ran first on each message and required identical signature bytes with both layouts. Verification time is the median of the per-signature means over 8 runs. Signing time excludes cache preparation, final verification, communication and file I/O. The `full` layout stores the entire cache. The `slice` layout keeps one level per middle tree.
- **Cache preparation.** Each worker builds the small cache one middle tree at a time. In a separate experiment we rotated profile order and ran preparation 3 times with 10 threads. `provision.csv` records total preparation time. The `setup_us` field in `records.csv` measures the comparison program building both caches together. Storage counts serialized auxiliary data only, excluding temporary memory and storage metadata.
- **Independent Astra run.** We used 8 threads for preparation and one for signing and verification, interleaving the profiles across 3 seeds with 80 messages each. With the full cache, GRAFT 196 took 6.07 ms to sign and 93.89 µs to verify. The first signature from the seed took 42.65 ms on 1 thread. The main table keeps results from this run separate.

For GRAFT 196 with only the top tree cached, we report the median `sign_us` from the single-threaded `seed` rows. This measures recomputing the middle region immediately after building the top tree. The expected cost of the first signature is 638,253 permutations, including 274,945 for the top tree. For profile 72, we used the original GRAFT-Wallet parameters and added the fixed key-generation cost of 15,728,640 permutations to the expected signing cost rounded up to 79,845.

## Authentication paths and caching

GRAFT 196 has 2²⁴ graphs. The three WOTS authentication trees have heights 6, 9 and 9 from bottom to top. The seed and position determine the child root signed by each higher-level WOTS key. The device uses the first 19 bytes of the seed hash as a public prefix and the last 13 as an identifier. The verifier hashes the identifier with the top root to bind it to the public key. The device can therefore select the message path without knowing the public key or receiving a root from another device.

The GRAFT 196 header consists of a 24-byte salt, four 32-bit counters and a 13-byte identifier. It is followed by 129 graph labels, 132 WOTS labels and 24 authentication path labels. The size is 53 + ⌈285 × 162 / 8⌉ = 5,825 bytes. Verification takes 911 permutations in all, with 1 for the message, 279 for the graph, 606 for WOTS, 24 for the authentication paths and 1 for binding the root.

During signing the device recomputes the bottom 4 levels of the middle tree. The app keeps 32 nodes and one top-level WOTS signature per middle tree. The top tree’s public data takes 21 × (2 × 512 − 2) = 21,462 bytes. Each region adds 32 × 21 + ⌈44 × 162 / 8⌉ + 4 = 1,567 bytes. All 512 regions together with the top tree take 823,766 bytes. We measured both a fully prepared app and recovery from the seed. For a growing cache, we estimate the mean number of regions reached by n independent uniform paths as 512 × (1 − (511/512)ⁿ).

The app must combine the 4,646-byte device response with stored public paths to produce the full signature. Independently of the C++ implementation, `relay.py` assembles and verifies the signature using just the device packet and public data. The two host implementations use different packet formats. Within each profile, Astra and this experiment produce the same **final signature format**.

## Scope of the security calculations

The analysis uses the classical ideal-permutation model. Single-user work counts public queries and final verification. Multi-user work also counts all signing requests. Even with the same graph geometry, the single-layer GRAFT theorem does not apply directly to GRAFT 196. The calculation sums the WOTS terms for three layers, adds a separate term for simultaneous matches of the prefix and identifier, and sums the original salt-guessing term over all users.

`report.py` reruns the GRAFT integer moment calculation. `curve.py` varies only the request count, keeping the authentication scheme and salt parameters fixed. It rounds binomial probabilities outward and chooses a cutoff for each user count. This changes the original estimate of 144.454 to 144.461. The table reports negative base-two logarithms of the coefficients under the same assumptions. They are conditional arithmetic estimates, with a full proof still open.

| Requests per key for GRAFT 196 | One user | Up to 2⁴⁰ users |
|---:|---:|---:|
| 130,687 | 159.68 | 151.99 |
| 16,777,216 | 159.68 | 151.06 |
| 33,981,680 | 159.68 | 144.46 |
| 67,963,360 | 157.45 | 134.15 |
| 135,926,720 | 144.33 | 119.49 |
| 339,816,800 | 120.72 | 90.26 |

The figures give no basis for assuming the same targets beyond 33,981,680 requests. This experiment did not evaluate quantum queries or implementation side channels.

## Profiles with a 26-byte salt

Astra benchmarked GRAFT 204 and the other [single-graph profiles](EARLIER.md) with fully prepared caches. The results are in `work/astra-standard/high.json`. We generated 240 signatures per profile using the same 40-byte messages and 3 seeds. Runs from the seed used 12 messages per seed. The table reports single-threaded times for the first signature, cached signing and verification. Separate parallel runs used up to 8 threads for key generation and tree recovery. Speedup depends on the hardware and need not scale linearly with the number of workers.

GRAFT 204 signatures occupy 55 + ⌈(149 + 24 + 138) × 162 / 8⌉ = 6,353 bytes. Verification takes 913 permutations. GRAFT 204 and 205 have the same numbers of graphs and labels. Their WOTS tree heights from bottom to top are 6 + 9 + 9 and 5 + 10 + 9, respectively. GRAFT 205 builds a bottom tree half the size at each signing operation, at the cost of a larger middle tree and more precomputation.

In a separate small-cache experiment, GRAFT 204 reconstructed a 6,353-byte signature from a 5,134-byte device response. Preparing the 844,758-byte cache took 1.50 seconds with 10 workers. In that run, median signing times were 7.07 ms with the full cache and 7.63 ms with the smaller one. leanSPHINCS Standard took 6.91 ms. The two programs agreed on all 160 public key, message and signature records from the first 16 examples of each of 10 shared profiles.

GRAFT 204 uses 81.12% of the numerical budget for 159 bits at 2⁴⁰ users. This figure sums the three WOTS terms and uses 2⁴⁰ × 2⁻²⁰⁸ for salt guessing. `work/astra-standard/proofcheck.py` independently recomputes the moments and checks the inequalities with integers rounded up. The conclusion assumes a security reduction for the extended protocol.

## Memory on a device without a cache

The GRAFT 204 streaming signer processes 155,904 bytes of SHAKE256 output in chunks of 672 bytes. For the largest authentication tree, it replaces the full array of 1,023 nodes with a stack of 9 nodes and writes sibling nodes directly to the output. The device produces the entire signature. Astra compared 240 signatures for each of 5 profiles. All 1,200 matched the original signatures. Median signing time for GRAFT 204 including seed recovery was 40.29 ms.

We also measured peak live memory allocated by ordinary C++ allocation calls inside the signing function, using 3 public seeds and 4 messages per seed. For GRAFT 204, the peak fell from 188,252 to 20,019 bytes. We counted the payload requested through global `operator new` and `new[]`. The measurement excludes the stack, allocator headers, separate aligned allocations and system libraries. It leaves total RAM use and suitability for a specific hardware wallet open.

```sh
cd work/standard
sh heap.sh 4
cd ../astra-standard
sh stream.sh 80
```

## Reproducing the single-graph experiments

After setting up Python, start at the root of the extracted archive.

```sh
cd work/standard/portable
python3 -B report.py
python3 -B relay.py
python3 -B retention.py
python3 -B curve.py
```

To repeat the measurements, run the following commands from `work/standard/portable` in a separate copy of the extracted archive. They overwrite the benchmark logs in that copy.

```sh
sh build.sh
./compare 25 128 196 198 200 202 > runs/records.csv
./stream 10 3 196 198 200 202 > runs/provision.csv
python3 -B report.py
python3 -B relay.py
python3 -B retention.py
```

To reproduce the early profiles 181 and 182, run `sh build.sh`, `./compare 25 128 4 181 182 > runs/records.csv` and `python3 -B report.py` in `work/standard/single`. In this experiment the device already knows its public key. The [original Astra report](work/astra-standard/RESULT.md) uses 0 for Automated and 1 for Standard, the reverse of the comparison program above.

To check the 26-byte salt experiments, run these commands from the root of the extracted archive.

```sh
python3 -B work/standard/common_vectors.py
cd work/astra-standard
python3 -B compare.py --high
python3 -B proofcheck.py
python3 -B helper.py 204 205 206 208 209
python3 -B verify_batch.py --high
cd ../standard/high
python3 -B report.py
python3 -B relay.py
python3 -B retention.py
python3 -B curve.py
```

To repeat the 8-thread interleaved benchmark, run `sh highbench.sh` in `work/astra-standard`. For the separate small-cache experiment, run `sh build.sh`, `./compare 25 128 204 205 206 208 209 > runs/records.csv` and `./stream 10 3 204 208 > runs/provision.csv` in `work/standard/high`.
