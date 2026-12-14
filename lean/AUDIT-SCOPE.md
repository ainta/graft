# GP3 proof scope and source audit

## Security claim

The 18 [wire security theorems](Graft/WireTargets.lean) use
`leanSphincs.Model.StronglyUnforgeable`
from the upstream [SUF-CMA model](Upstream/Model/SufCma.lean). The game
samples independent seeds for one fixed profile. It gives the adversary
all public keys, coins, adaptive signing requests, and forward and inverse
access to a single shared uniform permutation of 1,600 bits. The final
user, message and signature are chosen by the adversary. The verifier must
accept. The signing log must contain no identical successful response for
that user and message. This permits a new signature on an old message.

For every adversary and integer `q ≥ 1`, the probability of a win within
the work limit and the signing quota is at most `q / 2^bits`. These
conditions are part of the event. The game counts repeated requests and
failed attempts to sign. The quota of 32,610,000 requests applies only to
the user named in the forgery. There is no key corruption oracle.

Each of Verify, Short and Steady has the following bounds. The comparison
column uses the Automated profile of
[leanSPHINCS](Upstream/Statements/Security.lean) with the same quota and
counting mode.

| Users | GRAFT bits | Upstream bits | Work charged to q |
|---|---:|---:|---|
| 1 | 143 | 143 | Direct permutation queries and final verification calls |
| 1 through 2^10 | 143 | 139 | Direct queries, every signing request across all users and final verification calls |
| 1 through 2^20 | 140 | 136 | Same signing-request mode |
| 1 through 2^30 | 135 | 133 | Same signing-request mode |
| 1 through 2^40 | 130 | 130 | Same signing-request mode |
| 1 through 2^k | 143 − k | 143 − k | All permutation calls, including key generation, signing and final verification |

The last row is quantified over every natural k. Subtraction saturates
at zero, so this bound is vacuous when k ≥ 143. A signing request counts
as one in the signing-request mode regardless of the number of hashes
needed to answer it. In the all-calls mode, every permutation call used
to answer a request is charged separately.

[Correctness](Graft/Correctness.lean) uses the upstream
[correctness game](Upstream/Model/Correctness.lean), with failure at most
`q² / 2^436` on each profile. The adversary chooses the 32-byte seed and
the 36-byte message after its oracle queries. The bound includes signer
failure and rejection of an honest response.

This comparison covers the upstream Automated strong unforgeability and
correctness statements. Separate [seed recovery](Upstream/Statements/SeedRecovery.lean)
and [honest-party cost](Upstream/Statements/Costs.lean) statements in
the upstream repository have no corresponding public claim here. Mixed
profiles, quantum adversaries and security of the fixed real-world
Keccak-f implementation are outside this model.

## GP3 identity

The formal definitions were checked against the original parameter
generator, independent reference and Ethereum prototype. This checkout
includes the [selected profiles](../reference/sets.py), [reference
decoder](../reference/check.py) and [wide implementation](../reference/ethereum).
This comparison is
source review and arithmetic cross-checking. It does not certify the
C++, Rust, EVM, assembler, compiler, timing or cache implementation.

| Formal profile | ID | Upper + lower height | Initial / later slot bits | Layers | Word count | WOTS digits and sum | Signature bytes | Typed verifier hashes | GP3 verification permutations |
|---|---:|---|---|---:|---:|---|---:|---:|---:|
| `v1` | 15 | 22 + 1 | 5 / 6 | 10 | 392 | 44 and 126 | 2989 | 337 | 343 |
| `short143` | 17 | 21 + 3 | 3 / 5 | 13 | 378 | 28 and 309 | 2460 | 677 | 681 |
| `steady` | 20 | 22 + 0 | 5 / 5 | 16 | 110 | 39 and 182 | 2989 | 532 | 537 |

The last column is a cross-check against the prototype. Every accepted
verification has `p.verifyCalls` typed hashes. In these profiles the sole
multi-block verifier hash is the WOTS leaf, adding
`floor((32 + 19*z) / 136)` calls. [Permutation](Graft/Permutation.lean)
proves the per-input cost and the lower bound on successful verification
used by the reduction. The work in the game counts real oracle calls.

- [Profiles](Graft/MatchedProfiles.lean), [positions](Graft/Position.lean)
  and [paths](Graft/Paths.lean) fix word caps, digit sums, guard positions,
  layer owners, all chain indices and the two Merkle heights. WOTS signs
  the lower-tree root for graph index divided by `2^b`. All three profiles
  place every guard at the terminal depth.
- [Bytes](Graft/Bytes.lean), [addresses](Graft/Address.lean) and
  [inputs](Graft/Input.lean) give big-endian octets and a 32-byte header.
  Its first four bytes are `47 50 03 id`, followed by the 17-byte prefix
  and fields of widths 1, 4, 1, 1, 2, 1, 1. Role 1 uses a zero prefix and
  Keccak-256 of the header and seed, taking the first 17 bytes. Internal
  labels retain the first 146 bits, with six low zero bits in byte 19.
  The wire inputs for a fixed profile are proved injective.
- [Subject](Graft/Subject.lean) makes the GP3 message exactly 36 bytes
  with no context or prehash. Role 2 reads 24 bytes of SHAKE256 on header,
  seed and message. Role 3 is Keccak-256 on header, 19-byte root, message,
  salt and 4-byte counter. Role 23 is Keccak-256 on header, lower-tree
  root and 4-byte WOTS counter. Only signing and key generation require
  SHAKE256.
- [Expansion](Graft/Expansion.lean) consumes the role 10 SHAKE stream by
  descending layer, ascending owner, descending heap index, ascending
  guard digit. Role 20 consumes one SHAKE stream per WOTS leaf by digit.
  Roles 11–14 cover guard steps, edge steps, merges and initial-owner
  joins. Roles 21–22 cover WOTS steps and the endpoint hash. Role 24
  separates bottom and top parents using tree IDs 1 and 0 respectively.
  Chain addresses use the zero-based step just taken.
- [Codec](Graft/Codec.lean) uses complete accepted copies of the challenge
  set, followed by mixed-radix reduction with the graph index first, then
  initial owner, then repeated slot and lexicographic word index. WOTS
  uses complete copies of the unrestricted mixed-radix space and a sum
  test. Recomputing both 32-byte cutoffs from the formal parameters
  gave byte-for-byte matches to `params.inc` for all three profiles.
- [Search](Graft/Search.lean), [signing](Graft/Sign.lean) and
  [verification](Graft/Verify.lean) use the first passing counter of each
  search in the range 0 through `2^32 - 1`. A fixed seed, message and
  permutation determine the response. Either search can return no result.
  The verifier tests the supplied counters directly. The abstract scheme
  recomputes the entire finite graph, including unused sites. The proof
  charges these calls conservatively in the permutation transfer. Its
  key-generation and signing costs describe this mathematical evaluation
  strategy. The prototype computes only selected portions and caches the
  upper tree. It can evaluate two counter values together. The formal
  all-calls theorem refers to calls made by the Lean scheme. Applying
  the same all-calls claim to a faster implementation would require a
  separate argument about its call counts.

## Proof chain

[Hashing](Graft/Hashing.lean) and [Transfer](Graft/Transfer.lean) use the
upstream Keccak-256 and SHAKE256 sponge definitions with the same underlying
permutation. The transfer charges the full experiment in the quadratic
loss `Q² / 2^509`, including key generation and honest signing. Its random
oracle premise is proved in [RomSecurity](Graft/RomSecurity.lean), with
arbitrary byte-string oracle queries and an adaptive randomized adversary.

[Targets](Graft/Targets.lean) gives conditional reductions.
[CoverageProof](Graft/CoverageProof.lean) closes their coverage premises.
[LocalProof](Graft/LocalProof.lean) verifies the local moment tables for
up to eight visits. [TestedInputs](Graft/TestedInputs.lean) connects them
to the checked transition and square-root bounds. [LevelSound](Graft/LevelSound.lean)
bounds the conditional means and squared means. The per-profile level
runs prove the numerator equalities used in [LevelBudget](Graft/LevelBudget.lean)
and [LevelChecked](Graft/LevelChecked.lean). The level sums charge the
remaining occupancy tail. The maximum over users uses a second moment
on the low-occupancy part and a first moment on the rest.

[ConcreteSecurity](Graft/ConcreteSecurity.lean) combines these results
for one user and for up to 2^40 users with no remaining coverage
hypotheses. [TierBound](Graft/TierBound.lean) uses the same checked
moments with separate population limits and positive Young parameters.
[TierRate](Graft/TierRate.lean) bounds the WOTS rate before accounting
for shared prefixes by `63 / 2^150`. For the intermediate tiers its
combined setup, structural, WOTS, guessing and permutation-transfer
bound is `6 / 2^146` per charged unit for q up to the inverse target
rate. Larger q use the probability bound of one.
[SignMode](Graft/SignMode.lean) discharges each of the nine intermediate
population bounds. [AllCalls](Graft/AllCalls.lean) converts the one-user
result into the upstream auxiliary one-key game and applies the upstream
guessing reduction for the all-calls mode.

[Sign](Graft/Sign.lean) proves honest verification for every returned
signature and every oracle table. [CorrectSwap](Graft/CorrectSwap.lean)
bounds the probability of missing every accepted output at distinct
counter inputs by counting a swap of two permutation images.
[CorrectKeccak](Graft/CorrectKeccak.lean) connects this to the one-block
Keccak inputs and the 256-bit output projection. [CorrectNumbers](Graft/CorrectNumbers.lean)
checks that each decoder accepts at least 2⁻¹⁷ of the possible digests.
[CorrectContexts](Graft/CorrectContexts.lean) uses a union bound over at
most 2^800 contexts for each search. A single good permutation works for
every seed and message. [CorrectTyped](Graft/CorrectTyped.lean) proves
the full failure bound, including exhaustion of either search.

[WireFields](Graft/WireFields.lean) proves that each parser accepts
exactly the canonical output of its encoder. [WireCodec](Graft/WireCodec.lean)
defines the 17-byte prefix followed by a 19-byte left-aligned root in
the public key. The signature consists of a 24-byte salt, two 4-byte
big-endian counters and one densely packed bit stream. The opening
labels occur by increasing layer and digit, then owner siblings,
bottom siblings, WOTS chain labels and top siblings. Only the final
byte of the stream is padded, with zero low bits. Verify and Steady
have 162 labels and four unused bits. Short has 133 labels and six
unused bits. The parser rejects incorrect lengths, trailing bytes and
nonzero padding.

[WireScheme](Graft/WireScheme.lean) exposes a 32-byte seed and a fixed
36-byte message. Key and signature inputs to verification are arbitrary
byte lists. The formal verifier rejects malformed lengths or padding
before hashing. The prototype can evaluate the message challenge before
checking payload padding. These inputs cannot win either game.
[WireRun](Graft/WireRun.lean) proves that adaptive signing requests
preserve the transcript and every query count under translation.
[WireSecurity](Graft/WireSecurity.lean) proves that a winning byte-level
run gives a typed win with those same counts. [WireTargets](Graft/WireTargets.lean)
instantiates the resulting security statements and [Correctness](Graft/Correctness.lean)
gives the three wire correctness statements and the exact encoded sizes.

## Source provenance and packaging

The vendored source is from
[ethereum/lean-sphincs at a6d1db6](https://github.com/ethereum/lean-sphincs/tree/a6d1db60a25539857124079b45ddc0c08d9fca65/formal).
The source comparison covered all 540 vendored Lean files.
`Model` (6), `Scheme` (3), `Proof` (526) and `Statements` (5) match byte
for byte. Both [MIT](Upstream/LICENSE-MIT) and
[Apache-2.0](Upstream/LICENSE-APACHE) notices match as well. Retain those
files and [COMMIT](Upstream/COMMIT) with the vendored copy. The upstream
README lists MIT or Apache-2.0. The GRAFT-specific source needs its own
licensing decision from the owner.

The toolchain is Lean 4.36.0. The package entries in
[lake-manifest.json](lake-manifest.json) match upstream's pinned formal
manifest. All 13 installed revisions matched the pins at inspection.
The Git dependencies are fetched at build time and can be omitted from
a source-only package. The inspected top-level package license files
were Apache-2.0 for VCVio, mathlib, PolyFun, plausible, LeanSearchClient,
importGraph, proofwidgets, aesop, Qq, batteries and cslib, MIT for Cli,
and MIT plus Apache-2.0 for QuantumFoundations. A distribution bundling
their sources or binaries needs a separate notice review.

Include `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, the
entry module, all imported GRAFT sources, the vendored sources and notices,
and the desired audit modules. Exclude `.lake`, Git state, absolute local
path logs, temporary probes and development notes. No generated binary
or Python output is needed to check the Lean source. From a fresh
checkout with the Lean toolchain available, the intended commands are

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build Graft
lake env lean Audit.lean
```

The local moment proofs can use several GiB during a kernel check.
Use a single worker when memory is constrained. An optional source
regeneration pass for the local and occupancy candidate data is

```sh
mkdir -p logs
python3 scripts/local_tables.py
python3 scripts/levels.py
python3 scripts/level_constants.py
python3 scripts/level_runs.py
```

The optional `--cross-check` flag to the first script uses the sibling
[reference directory](../reference). A clean temporary regeneration using the four
scripts above reproduced all six generated Lean modules byte for byte.
Python produces candidate data only. Lean checks the local proofs and
level budget inequalities. A direct `#print axioms`
inspection of all 18 wire security theorems, three correctness theorems
and three size theorems returned only `propext`, `Classical.choice` and
`Quot.sound`. Upstream's separate global checks, test vectors and
certificate regeneration tools are outside this vendored subset.
