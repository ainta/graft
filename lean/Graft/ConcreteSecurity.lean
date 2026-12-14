module
public import Graft.Targets
public import Graft.CoverageProof
@[expose] public section

/-!
# Concrete strong unforgeability for the GP3 typed model

The classical adversary has forward and inverse access to the ideal
permutation. The single-user cost counts direct and verifier calls.
The multi-user cost additionally charges the signing oracle. In both
cases the signing quota is per target key.
-/
noncomputable section
namespace Graft.Rpm
open leanSphincs.Model
open scoped Classical
set_option exponentiation.threshold 1024

/-- GRAFT-ETH-Verify, one user. -/
theorem single_v1 :
    StronglyUnforgeable (scheme v1) 1 [({.signTarget},32_610_000)]
      {.direct,.verifier} 143 := by
  apply single_v1_of_coverage
  simpa only [Nat.cast_ofNat] using coverage_v1.1

/-- GRAFT-ETH-Verify, up to 2^40 users. -/
theorem many_v1 :
    StronglyUnforgeable (scheme v1) (2^40) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 130 := by
  apply many_v1_of_coverage
  simpa only [Nat.cast_ofNat] using coverage_v1.2

/-- GRAFT-ETH-Short, one user. -/
theorem single_short143 :
    StronglyUnforgeable (scheme short143) 1 [({.signTarget},32_610_000)]
      {.direct,.verifier} 143 := by
  apply single_short143_of_coverage
  simpa only [Nat.cast_ofNat] using coverage_short143.1

/-- GRAFT-ETH-Short, up to 2^40 users. -/
theorem many_short143 :
    StronglyUnforgeable (scheme short143) (2^40) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 130 := by
  apply many_short143_of_coverage
  simpa only [Nat.cast_ofNat] using coverage_short143.2

/-- GRAFT-ETH-Steady, one user. -/
theorem single_steady :
    StronglyUnforgeable (scheme steady) 1 [({.signTarget},32_610_000)]
      {.direct,.verifier} 143 := by
  apply single_steady_of_coverage
  simpa only [Nat.cast_ofNat] using coverage_steady.1

/-- GRAFT-ETH-Steady, up to 2^40 users. -/
theorem many_steady :
    StronglyUnforgeable (scheme steady) (2^40) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 130 := by
  apply many_steady_of_coverage
  simpa only [Nat.cast_ofNat] using coverage_steady.2

end Graft.Rpm
end

