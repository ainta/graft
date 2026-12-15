# Review guide for the GP5 theorems

## The experiment

The [public game](Upstream/Model/SufCma.lean) samples independent seeds for one fixed profile. A classical adversary sees all public keys, can make adaptive signing requests and has forward and inverse access to one shared uniform permutation of 1,600 bits. The adversary chooses the final user, message and signature. Winning requires acceptance and the absence of that exact response to a signing request on that message for that user. A different signature on a previously signed message qualifies.

The event also requires a work budget and a cap on requests for the eventual target. Other users do not each have to remain under that cap. The multi-user signing-request mode charges the adversary for all requests, including those to other users. A verifier charges the cost of checking the final output. The separate all-permutation mode charges for calls made during key generation and signing. Its lower bound for up to 2ᵈ users is max(159 − d, 0) bits.

[CurrentModel](Graft/CurrentModel.lean) embeds the two definitions from the [14 December model](../upstream/current/SufCma.lean) and proves the singleton-budget conversion. The spelling of the public interface changed between the base proof revision and the comparison revision. The forgery experiment and meaning of the counts agree. Read [Audit.lean](Audit.lean) for both sets of statements. The theorem inventory includes alternate formulations of the same claims.

## From a forgery to coverage

1. [Bytes](Graft/Bytes.lean), [Address](Graft/Address.lean), [Input](Graft/Input.lean) and [Hashing](Graft/Hashing.lean) specify the domains, encodings and two sponges. The Keccak-256 and SHAKE256 definitions share a permutation.
2. [Sign](Graft/Sign.lean) defines the honest algorithms. [Authenticate](Graft/Authenticate.lean) follows an accepting check back through the top tree, WOTS commitments, graph and guard chains. [Disclosure](Graft/Disclosure.lean) treats repeated disclosures across shared nodes.
3. [TypedSecurity](Graft/TypedSecurity.lean) bounds the typed game. [RomSecurity](Graft/RomSecurity.lean) allows arbitrary byte-string queries and randomized adaptive adversaries. [Transfer](Graft/Transfer.lean) charges the entire experiment in the quadratic permutation-transfer term, including honest calls outside the adversarial work count.
4. [LocalProof](Graft/LocalProof.lean) and the profile-specific modules check local conditional counts through eight visits. [TestedInputs](Graft/TestedInputs.lean) connects these to the transition and root bounds. [LevelSound](Graft/LevelSound.lean) and the level runs certify conditional first and second moments. Concentration uses two target openings under one signing history. [TierBound](Graft/TierBound.lean) applies a different squared inequality to each population. A first-moment bound pays for high occupancies and the remaining tail.
5. [Numeric](Graft/Numeric.lean) caps the setup, query and transfer terms and proves the integer test with denominator 2⁴⁰⁸. [SignMode](Graft/SignMode.lean) discharges the Automated conditions. [WalletLemmas](Graft/WalletLemmas.lean) changes occupancy and request budgets. [Relay](Graft/Relay.lean) checks the two-graph grouping at the Automated quota. [AllCalls](Graft/AllCalls.lean) covers the separate all-permutation mode.
6. [WireRun](Graft/WireRun.lean) preserves the transcript and counts for adaptive requests. [WireSecurity](Graft/WireSecurity.lean) reduces a successful byte-string adversary to a typed one. [WireTargets](Graft/WireTargets.lean), [Current](Graft/Current.lean), [Wallet](Graft/Wallet.lean) and [Relay](Graft/Relay.lean) give the concrete results.

## Correctness and encoding

An accepted output of the signer verifies for every oracle table. [CorrectSwap](Graft/CorrectSwap.lean) counts a swap of two permutation outputs to bound the probability of missing every acceptable challenge. [CorrectKeccak](Graft/CorrectKeccak.lean) handles the one-block counter inputs. [CorrectNumbers](Graft/CorrectNumbers.lean) establishes acceptance of at least 2⁻²⁰ per uniform digest. [CorrectContexts](Graft/CorrectContexts.lean) uses at most 2⁸³² contexts for each search. [CorrectTyped](Graft/CorrectTyped.lean) and [Correctness](Graft/Correctness.lean) give failure probability at most q² / 2⁴³⁶ even for a seed and message chosen after direct queries.

[WireFields](Graft/WireFields.lean) and [WireCodec](Graft/WireCodec.lean) specify a 19-byte prefix and left-aligned 162-bit root in 21 bytes. Signatures carry a 24-byte salt, two 4-byte big-endian counters, and one MSB-first stream of 162-bit labels. The labels appear in increasing layer and digit order, followed by owner siblings, lower siblings, WOTS labels and upper siblings. The parser rejects wrong lengths or nonzero low padding bits. [WireScheme](Graft/WireScheme.lean) uses 32-byte seeds, fixed 40-byte messages and arbitrary byte lists for public keys and signatures.

## Verification costs and boundaries

[VerifierPermutations](Graft/VerifierPermutations.lean) and [CostTargets](Graft/CostTargets.lean) count the actual forward permutation calls of the formal verifier. They include all rate blocks of the WOTS leaf. An arbitrary input is bounded by the tabulated count and an accepting input attains it. The extra public-key hash in the frame experiment is outside the scheme verifier.

## Cached signing

[FastTargets](Graft/FastTargets.lean) exports 12 declarations per profile for the cached byte scheme. Together with 90 byte-level declarations for the eager algorithm and 60 statements in the comparison interface, the inventory has 270 entries. These include alternate formulations and arithmetic lemmas.

* [FastKey](Graft/FastKey.lean), [FastPath](Graft/FastPath.lean) and [FastLeaf](Graft/FastLeaf.lean) implement the sparse public cache and recompute the missing siblings. The reported bytes count retained digests. They exclude temporary buffers.
* [FastPlan](Graft/FastPlan.lean), [FastEval](Graft/FastEval.lean) and [FastSign](Graft/FastSign.lean) construct only the selected group and prove the pointwise output equalities for a fixed hash table. [FastScheme](Graft/FastScheme.lean) supplies correctness and key generation and verification costs.
* [FastRun](Graft/FastRun.lean) and [FastSecurity](Graft/FastSecurity.lean) relate the two signing games at each fixed permutation. For modes that ignore internal key generation and signing work, the charged transcript is preserved. The all-call corollary uses the one-user result for the new algorithm and charges its own honest calls.
* [FastReject](Graft/FastReject.lean), [FastContexts](Graft/FastContexts.lean), [FastScan](Graft/FastScan.lean), [FastTime](Graft/FastTime.lean) and [FastSigning](Graft/FastSigning.lean) cover both searches and the fixed signing work. The two context spaces have sizes at most 2⁸²⁶ and 2³³⁷. A without-replacement bound followed by a union bound gives the same bad-permutation probability of at most 2⁻¹⁶⁰ for any profile. The statement holds separately for each profile.

## Implementation boundary

The Lean kernel does not check the C++ binaries, EVM bytecode, compiler, zkDSL or proving system. The security statements cover the classical ideal permutation experiment. Quantum adversaries, independent audits and NIST security categories are outside the claims.

## Provenance

[Upstream](Upstream) contains the leanSPHINCS prerequisites pinned in [COMMIT](Upstream/COMMIT), with their MIT and Apache 2.0 license files. [The comparison snapshot](../upstream/current) records the new public model, cost statements and benchmark reference. Untrusted Python generators are included to reproduce the data. Machine checking starts from the Lean sources and the pinned Lake dependencies.
