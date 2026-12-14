# GP3 proof scope and source audit

## Security claim

The six requested endpoints use `leanSphincs.Model.StronglyUnforgeable`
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

| Users | Bits | Work charged to q |
|---|---:|---|
| 1 | 143 | Direct permutation queries and final verification calls |
| Every number from 1 through 2^40 | 130 | Direct permutation queries, every signing request for every user, and final verification calls |

These are the Automated single-user endpoint and the last Automated
sign-mode endpoint in [upstream security](Upstream/Statements/Security.lean).
The intermediate 139-, 136- and 133-bit tiers, the separate all-calls
counting mode, mixed profiles, seed recovery and a signing-time tail bound
lie outside these six claims. A classical random permutation theorem
does not establish a quantum bound or security of the fixed real-world
Keccak-f implementation.

## GP3 identity

I checked the formal definitions against the GP3 parameter generator,
the independent reference and the Ethereum prototype. The reference
inputs are preserved in `../reference/sets.py`, `../reference/reference.py`,
`../reference/ethereum/params.inc` and `../reference/ethereum/gs.hpp` with the wide configuration. This comparison is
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
  test. I recomputed both 32-byte cutoffs from the formal parameters and
  found byte-for-byte matches to `params.inc` for all three profiles.
- [Search](Graft/Search.lean), [signing](Graft/Sign.lean) and
  [verification](Graft/Verify.lean) use the first passing counter of each
  search in the range 0 through `2^32 - 1`. A fixed seed, message and
  permutation determine the response. Either search can return no result.
  The verifier tests the supplied counters directly. The abstract scheme
  recomputes the entire finite graph, including unused sites. The proof
  charges these calls conservatively in the permutation transfer. Its
  key-generation and signing costs describe this mathematical evaluation
  strategy. The prototype computes only selected portions and caches the
  upper tree.

## Proof boundaries

[Hashing](Graft/Hashing.lean) and [Transfer](Graft/Transfer.lean) use the
upstream Keccak-256 and SHAKE256 sponge definitions with the same underlying
permutation. The transfer charges the full experiment in the quadratic
loss `Q² / 2^509`, including key generation and honest signing. Its random
oracle premise is proved in [RomSecurity](Graft/RomSecurity.lean), with
arbitrary byte-string oracle queries and an adaptive randomized adversary.

[Targets](Graft/Targets.lean) states the intermediate reductions. The
coverage premises have been discharged in [CoverageProof](Graft/CoverageProof.lean).
[LocalProof](Graft/LocalProof.lean) certifies local moment tables through
eight visits. [LevelSound](Graft/LevelSound.lean) proves the layered
integer evaluator conservative. The level runs recompute every required
numerator by kernel reduction. [LevelBudget](Graft/LevelBudget.lean)
and [LevelChecked](Graft/LevelChecked.lean) connect these results to
the probability bounds. [ConcreteSecurity](Graft/ConcreteSecurity.lean)
has the six final results for the typed scheme.

[Sign](Graft/Sign.lean) proves correctness of every returned signature.
[CorrectTyped](Graft/CorrectTyped.lean) bounds failure including exhaustion
for an adaptively chosen seed and message. These statements use typed
inputs and outputs. The implementation comparison is a source review.

## Source provenance and packaging

The vendored source is from
[ethereum/lean-sphincs at a6d1db6](https://github.com/ethereum/lean-sphincs/tree/a6d1db60a25539857124079b45ddc0c08d9fca65/formal).
I compared all 540 vendored Lean files against the pinned checkout.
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
```

The optional `--cross-check` flag reads the sibling reference implementation. Python produces candidate data only. The local proofs
and level budget inequalities are checked by Lean. The audit modules
reported only `propext`, `Classical.choice` and `Quot.sound` among their
dependencies, with the concrete numerical budget theorems requiring only
`propext`. Upstream's separate global checks, test vectors and certificate
regeneration tools are not part of this vendored subset.
