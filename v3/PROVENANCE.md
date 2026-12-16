# Scope of this snapshot

## Which comparison this replaces

The earlier GRAFT-ETH brief used 36-byte public keys and messages, 146-bit GRAFT labels, a 143-bit single-user target and 32,610,000 signing requests. Those signatures, timings, gas figures and leanVM guests are separate experiments. The GP5 article and page only use the new fixed profiles. Older candidates with a 2²⁴ quota are outside this comparison.

The initial planning figures below were supplied without their originating JSON. They are recorded as search targets. The final column in each pair comes from the current certificates. Sign uses the ceiling of the ideal scalar estimate in the new column. Costs in the planning figures were not independently reproduced.

| Profile | Initial bytes | GP5 bytes | Initial sign | GP5 sign | Initial verify | GP5 verify |
|---|---:|---:|---:|---:|---:|---:|
| Short | 3,192 | 3,090 | 3,493,434 | 510,853 | 914 | 644 |
| Swift | 4,484 | 3,961 | 79,088 | 77,698 | 917 | 575 |
| Balanced | 3,796 | 3,495 | 582,218 | 197,229 | 530 | 490 |
| Verify | 4,500 | 4,467 | 2,785,997 | 184,767 | 328 | 326 |
| Verify-Fast | 4,762 | 4,649 | 991,563 | 107,281 | 343 | 336 |

The profile names express the priorities during selection. They do not certify an optimum. Core and Relay use the same graph and one-time alphabets. The lower grouping depth changes from zero to one, moving half of the key-generation work to on-demand computation over a second graph. Wallet-Short, Wallet and Wallet-Core use smaller upper trees at the Standard quota. Tag selection is external to the signature.

## Pinned material

- [Ethereum leanSPHINCS PR 90](https://github.com/ethereum/lean-sphincs/pull/90) supplies the 20-byte comparison set. The [scheme table and reference source](https://github.com/ethereum/lean-sphincs/tree/b8baf1bfaf5037632236cad4cb3479dfc36985fb) are pinned in `upstream/COMMIT`. The [public interface](https://github.com/ethereum/lean-sphincs/tree/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal) is pinned in `upstream/current/COMMIT`. The reference Python files at these revisions match byte for byte.
- The [formal dependency](https://github.com/ethereum/lean-sphincs/tree/a6d1db60a25539857124079b45ddc0c08d9fca65/formal) is recorded in `lean/Upstream/COMMIT`. Its presence does not make the earlier parameter set the benchmark. Imported Lean sources and source notices remain under `lean/Upstream`, `upstream` and `native`. The manifest pins VCVio and mathlib dependencies.
- The [frame draft](https://github.com/ethereum/EIPs/blob/b65a019600003b4dd7e8a4b39bc7961f7edecd95/EIPS/eip-8141.md) defines a legacy built-in verifier. The test uses a local contract wrapper for each 40-byte verifier. Contract bytecode, native pricing arithmetic and transaction floor are separate measurements or calculations.
- The [leanVM source](https://github.com/leanEthereum/leanVM/tree/bbb3612a0fa14ecc0a0f7e829a2ad78e20eb7138) is retrieved by the optional build script. The local generator, host interface, replay program and proof records are included. Each 16-signature guest measurement uses three timed batches per run. The 12 distinct-key proofs and 51 one-key proofs are independent serialized artifacts.
- Guarded sharing originates in [Ren and Yu, ePrint 2026/2502](https://eprint.iacr.org/2026/2502). The [layered-ring note](https://github.com/bramcohen/layered-ring-hash-signatures) reports different workloads. [FIPS 205](https://doi.org/10.6028/NIST.FIPS.205) and the [SP 800-230 initial public draft](https://doi.org/10.6028/NIST.SP.800-230.ipd) provide context for stateless and limited-use signatures. The quotas and security experiments in this packet come from leanSPHINCS.

Sunghyeon Jo (QED) is the author of the GRAFT-160 manuscript. The measurements use public test inputs. Each security statement fixes one profile. The [follow-up experiments](https://github.com/ainta/graft/tree/main/experiments/ethereum160) cover the upstream 20-byte guest, revised frame budgets and signing beyond the quota.
