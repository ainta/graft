module
public import Graft.TierBound
public import Graft.Correctness

@[expose] public section

/-!
# Standard signing quota
The conditional per-occupancy moments depend only on the local layout,
owner bits and number of rounds. Reuse their kernel checks and redo the
occupancy, user and final rate calculation at 130,687 signing requests.
-/
noncomputable section
namespace Graft.Second.Standard
open leanSphincs.MultiUser.Cover
open scoped ENNReal
set_option exponentiation.threshold 1024
def quota := 130_687

variable (p : Profile) [Nonempty (Word p)]
variable (L m : ℕ) (u v : ℕ → ℕ)

def makeLevels (hm : m ≤ L) (hx : quota < (L+2) * 2^p.h)
    (hu : ∀ s ≤ L, selectionMean s (instanceFraction (Covers p)) ≤ (u s : ℝ) / 2^336)
    (hv : ∀ s ≤ m, selectionMean s (fun X => instanceFraction (Covers p) X ^ 2) ≤
        (v s : ℝ) / 2^336) :
    Levels (instanceFraction (Covers p)) p.h quota where
  L := L
  m := m
  P j := scaled (levelP p.h quota L j)
  u j := scaled (u j)
  v j := scaled (v j)
  T := scaled (levelT p.h quota L)
  hm := hm
  hu j hj := (hu j hj).trans_eq (scaled_eq _).symm
  hv j hj := (hv j hj).trans_eq (scaled_eq _).symm
  hP := levelP_bound p.h quota L
  hT := levelT_bound p.h quota L hx

def tierTest (p : Profile) (L m : ℕ) (u v : ℕ → ℕ) (k b : ℕ) :=
  tierFits (2^k) p.h b (firstNum p.h quota L u)
    (highNum p.h quota L m u) (secondNum p.h quota L m v)

structure CheckedTiers (p : Profile) (L m : ℕ) (u v : ℕ → ℕ) : Prop where
  hm : m ≤ L
  hx : quota < (L+2) * 2^p.h
  hu : ∀ s ≤ L, selectionMean s (instanceFraction (Covers p)) ≤ (u s:ℝ) / 2^336
  hv : ∀ s ≤ m, selectionMean s (fun X => instanceFraction (Covers p) X ^ 2) ≤
    (v s:ℝ) / 2^336

theorem checked_tiers {p : Profile} [Nonempty (Word p)] {P : Lane.Input}
    {L m : ℕ} {u v : ℕ → ℕ} (h : P.Verified p) (hl : L ≤ 92)
    (hu : ∀ s ≤ L, P.firstNum s = u s) (hv : ∀ s ≤ m, P.jointNum s = v s)
    (hk : m ≤ L ∧ quota < (L+2) * 2^p.h) : CheckedTiers p L m u v := by
  refine ⟨hk.1,hk.2,?_,?_⟩
  · intro s hs
    rw [← hu s hs]
    exact h.first_bound (hs.trans hl)
  · intro s hs
    rw [← hv s hs]
    exact h.joint_bound (hs.trans (hk.1.trans hl))

theorem CheckedTiers.single {p : Profile} [Nonempty (Word p)] {L m : ℕ} {u v : ℕ → ℕ}
    (h : CheckedTiers p L m u v) {b : ℕ}
    (hc : firstNum p.h quota L u ≤ allowed b) :
    maxCover p 1 quota ≤ Rpm.fraction200 b := by
  let B := makeLevels p L m u v h.hm h.hx h.hu h.hv
  have hf : WSum B.P B.u B.L + B.T = normalized (firstNum p.h quota L u) :=
    firstNum_eq p.h quota L u
  apply (coverMax_one (Covers p) p.h quota _ B.first).trans
  apply ENNReal.ofReal_le_ofReal
  refine hf.trans_le (le_trans (b := normalized (allowed b)) ?_ ?_)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)
  · rw [normalized_allowed]

theorem CheckedTiers.cover {p : Profile} [Nonempty (Word p)] {L m : ℕ} {u v : ℕ → ℕ}
    (h : CheckedTiers p L m u v) {k b : ℕ} (hc : tierTest p L m u v k b = true)
    (n : ℕ) (hn : n ≤ 2^k) :
    maxCover p n quota ≤ Rpm.fraction200 b := by
  let B := makeLevels p L m u v h.hm h.hx h.hu h.hv
  have hf : WSum B.P B.u B.L + B.T = normalized (firstNum p.h quota L u) :=
    firstNum_eq p.h quota L u
  have ht : WSum B.P (high B.u B.m) B.L + B.T =
      normalized (highNum p.h quota L m u) :=
    highNum_eq p.h quota L m u
  have hs : WSum B.P B.v B.m = normalized (secondNum p.h quota L m v) :=
    levelSum_eq p.h quota L m v
  unfold tierTest at hc
  obtain ⟨w,hw,hle⟩ := tier_estimate hc hn
  apply (B.maximum (covers_mono p) n w hw).trans
  apply ENNReal.ofReal_le_ofReal
  rw [Levels.second,hf,ht,hs]
  exact hle

end Graft.Second.Standard

namespace Graft.Rpm
open leanSphincs.Model ENNReal Codec
open scoped Classical
variable {p : Profile} [Layout p] {k q bits : ℕ}
set_option exponentiation.threshold 1024
theorem standard_single (h : Parameters p) {c : ℕ}
    (hc : maxCover p 1 Second.Standard.quota ≤ fraction200 k)
    (hk : (challengeCopies p * Fintype.card (Challenge p)) * k ≤ c * 2^256)
    (hr : rateNum 1 (wotsCopies p) c * 2^159 ≤ 2^408) :
    StronglyUnforgeable (scheme p) 1 [({.signTarget},130_687)]
      {.direct,.verifier} 159 := by
  have := h.wots
  have := h.challenges
  intro n hn hn' q hq a
  obtain rfl : n = 1 := le_antisymm hn' hn
  refine (single_bound (q := q) h.eth ((by decide : Second.Standard.quota ≤ limit).trans h.quota) a).trans ?_
  rcases le_total q (2^159) with hu|hu
  · exact (min_le_right _ _).trans
      (bound_le h (by decide) le_rfl hq hc hk hr
        (total_square h (by decide) hq hu ((by decide : Second.Standard.quota ≤ limit).trans (Nat.le_add_right _ _))))
  · exact (min_le_left _ _).trans (big_budget hu)

theorem standard_many (h : Parameters p) {u c : ℕ}
    (hpop : u ≤ 40) (hbits : bits ≤ 159)
    (hc : ∀ n : ℕ, n ≤ 2^u → maxCover p n Second.Standard.quota ≤ fraction200 k)
    (hk : (challengeCopies p * Fintype.card (Challenge p)) * k ≤ c * 2^256)
    (hr : rateNum (2^u) (wotsCopies p) c * 2^bits ≤ 2^408) :
    StronglyUnforgeable (scheme p) (2^u) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} bits := by
  have := h.wots
  have := h.challenges
  intro n hn hn' q hq a
  have hl := hn'.trans (Nat.pow_le_pow_right (by decide) hpop)
  refine (many_bound (q := q) h.eth ((by decide : Second.Standard.quota ≤ limit).trans h.quota) a).trans ?_
  rcases le_total q (2^bits) with hu|hu
  · exact (min_le_right _ _).trans
      (bound_le h hl hn' hq (hc n hn') hk hr (total_square h hl hq
        (hu.trans (Nat.pow_le_pow_right (by decide) hbits)) (Nat.le_add_left _ _)))
  · exact (min_le_left _ _).trans (big_budget hu)

end Graft.Rpm
end
end
