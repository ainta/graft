module
public import Graft.SignMode
public import Graft.WireSecurity
public import Graft.Correctness
public import Graft.AllCalls
@[expose] public section

/-!
# GRAFT-ETH on canonical byte strings

Each of the three fixed schemes accepts 36-byte messages. All bounds
use 32,610,000 signing requests for the key named in the forgery.
The sign-mode tiers count all signing requests in the work budget.
The all-calls result counts every ideal-permutation call, including
calls of the key generator and signer. Correctness and exact output
sizes are in Graft.Correctness.
-/
noncomputable section
namespace Graft.Wire
open leanSphincs.Model
open scoped Classical

/-! ## GRAFT-ETH-Verify -/

theorem single_v1 :
    StronglyUnforgeable (scheme v1 (by decide)) 1 [({.signTarget},32_610_000)]
      {.direct,.verifier} 143 :=
  security v1 (by decide) Rpm.single_v1

theorem many_v1_10 :
    StronglyUnforgeable (scheme v1 (by decide)) (2^10) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 143 :=
  security v1 (by decide) Rpm.many_v1_10

theorem many_v1_20 :
    StronglyUnforgeable (scheme v1 (by decide)) (2^20) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 140 :=
  security v1 (by decide) Rpm.many_v1_20

theorem many_v1_30 :
    StronglyUnforgeable (scheme v1 (by decide)) (2^30) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 135 :=
  security v1 (by decide) Rpm.many_v1_30

theorem many_v1_40 :
    StronglyUnforgeable (scheme v1 (by decide)) (2^40) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 130 :=
  security v1 (by decide) Rpm.many_v1

theorem all_v1 (k : ℕ) :
    StronglyUnforgeable (scheme v1 (by decide)) (2^k) [({.signTarget},32_610_000)]
      {.direct,.keygen,.signer,.verifier} (143-k) :=
  all_calls _ single_v1 k

/-! ## GRAFT-ETH-Short -/

theorem single_short143 :
    StronglyUnforgeable (scheme short143 (by decide)) 1 [({.signTarget},32_610_000)]
      {.direct,.verifier} 143 :=
  security short143 (by decide) Rpm.single_short143

theorem many_short143_10 :
    StronglyUnforgeable (scheme short143 (by decide)) (2^10) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 143 :=
  security short143 (by decide) Rpm.many_short143_10

theorem many_short143_20 :
    StronglyUnforgeable (scheme short143 (by decide)) (2^20) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 140 :=
  security short143 (by decide) Rpm.many_short143_20

theorem many_short143_30 :
    StronglyUnforgeable (scheme short143 (by decide)) (2^30) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 135 :=
  security short143 (by decide) Rpm.many_short143_30

theorem many_short143_40 :
    StronglyUnforgeable (scheme short143 (by decide)) (2^40) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 130 :=
  security short143 (by decide) Rpm.many_short143

theorem all_short143 (k : ℕ) :
    StronglyUnforgeable (scheme short143 (by decide)) (2^k) [({.signTarget},32_610_000)]
      {.direct,.keygen,.signer,.verifier} (143-k) :=
  all_calls _ single_short143 k

/-! ## GRAFT-ETH-Steady -/

theorem single_steady :
    StronglyUnforgeable (scheme steady (by decide)) 1 [({.signTarget},32_610_000)]
      {.direct,.verifier} 143 :=
  security steady (by decide) Rpm.single_steady

theorem many_steady_10 :
    StronglyUnforgeable (scheme steady (by decide)) (2^10) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 143 :=
  security steady (by decide) Rpm.many_steady_10

theorem many_steady_20 :
    StronglyUnforgeable (scheme steady (by decide)) (2^20) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 140 :=
  security steady (by decide) Rpm.many_steady_20

theorem many_steady_30 :
    StronglyUnforgeable (scheme steady (by decide)) (2^30) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 135 :=
  security steady (by decide) Rpm.many_steady_30

theorem many_steady_40 :
    StronglyUnforgeable (scheme steady (by decide)) (2^40) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 130 :=
  security steady (by decide) Rpm.many_steady

theorem all_steady (k : ℕ) :
    StronglyUnforgeable (scheme steady (by decide)) (2^k) [({.signTarget},32_610_000)]
      {.direct,.keygen,.signer,.verifier} (143-k) :=
  all_calls _ single_steady k

end Graft.Wire
end
end
