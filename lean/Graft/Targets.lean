module
public import Graft.Automated
public import Graft.CheckedProfiles

@[expose] public section

/-!
# Concrete Ethereum GP3 targets

These reduction theorems state their remaining finite coverage premise
explicitly. All algorithmic, probabilistic, transfer, budget and other
numerical steps are discharged here.
-/

noncomputable section
namespace Graft.Rpm

open leanSphincs.Model ENNReal
open scoped Classical

theorem single_v1_of_coverage
    (hc : maxCover v1 1 32_610_000 ≤ ENNReal.ofReal ((1000000000000000000:ℝ) / 2^200)) :
    StronglyUnforgeable (scheme v1) 1 [({.signTarget},32_610_000)]
      {.direct,.verifier} 143 :=
  automated_single (k := 1000000000000000000) parameters_v1 hc (by decide +kernel)

theorem many_v1_of_coverage
    (hc : ∀ n : ℕ, 1 ≤ n → n ≤ 2^40 →
      maxCover v1 n 32_610_000 ≤ ENNReal.ofReal ((116000000000000000000000000:ℝ) / 2^200)) :
    StronglyUnforgeable (scheme v1) (2^40) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 130 :=
  automated_many (k := 116000000000000000000000000) parameters_v1 hc (by decide +kernel)

theorem single_short143_of_coverage
    (hc : maxCover short143 1 32_610_000 ≤ ENNReal.ofReal ((1000000000000000000:ℝ) / 2^200)) :
    StronglyUnforgeable (scheme short143) 1 [({.signTarget},32_610_000)]
      {.direct,.verifier} 143 :=
  automated_single (k := 1000000000000000000) parameters_short143 hc (by decide +kernel)

theorem many_short143_of_coverage
    (hc : ∀ n : ℕ, 1 ≤ n → n ≤ 2^40 →
      maxCover short143 n 32_610_000 ≤ ENNReal.ofReal ((116000000000000000000000000:ℝ) / 2^200)) :
    StronglyUnforgeable (scheme short143) (2^40) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 130 :=
  automated_many (k := 116000000000000000000000000) parameters_short143 hc (by decide +kernel)

theorem single_steady_of_coverage
    (hc : maxCover steady 1 32_610_000 ≤ ENNReal.ofReal ((1000000000000000000:ℝ) / 2^200)) :
    StronglyUnforgeable (scheme steady) 1 [({.signTarget},32_610_000)]
      {.direct,.verifier} 143 :=
  automated_single (k := 1000000000000000000) parameters_steady hc (by decide +kernel)

theorem many_steady_of_coverage
    (hc : ∀ n : ℕ, 1 ≤ n → n ≤ 2^40 →
      maxCover steady n 32_610_000 ≤ ENNReal.ofReal ((630000000000000000000000:ℝ) / 2^200)) :
    StronglyUnforgeable (scheme steady) (2^40) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 130 :=
  automated_many (k := 630000000000000000000000) parameters_steady hc (by decide +kernel)

end Graft.Rpm
end
end
