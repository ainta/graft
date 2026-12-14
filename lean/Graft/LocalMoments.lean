module
public import Graft.LocalMobius

@[expose] public section

/-!
# The first and second local moments

The signed sum is an exact count, including choices for the positions
of the x and y visits. The generating functions used for numerical
evaluation are proved equivalent to this expression in later modules.
-/

noncomputable section
namespace Graft.Local
open PathMean leanSphincs.MultiUser.Cover
open scoped Classical

variable {p : Profile} {s k v w d : ℕ}

def signedTotal (z : Box p → ℕ) (k j v w : ℕ) : ℤ :=
  ∑ m : Box p, signAt m * (shell k m : ℤ) *
    ((multiplicity j v w * ways (count m) (z m) (off m-z m) j v w : ℕ) : ℤ)

variable [Terminal p]

theorem weighted_grid (S : Visitors s) (x : Slot p) (Y : Entry p → Prop)
    (hv : 0 < v) (hk : 0 < k) (C : Column p s) :
    (if conditioned S x Y v w C then wordPart S C x else 0)^k =
      (∑ m : Box p, (signAt m : ℝ) * (shell k m : ℝ) *
        ind (ceiling S C x ≤ m ∧ conditioned S x Y v w C)) / (n p : ℝ)^k := by
  by_cases h : conditioned S x Y v w C
  · have he : 0 < visits S C x := h.1.symm ▸ hv
    simp only [h,ite_true,and_true,wordPart_eq _ _ _ he,div_pow,grid_power]
  · simp [h,ind,zero_pow hk.ne']

theorem event_power (S : Visitors s) (x : Slot p) (Y : Entry p → Prop)
    (sep : ∀ u : Entry p, u.1 = x → ¬Y u) (z : Box p → ℕ)
    (hz : ∀ m, mass (fun u => allowed x m u ∧ Y u) = z m)
    (hle : v+w ≤ S.card) (hv : 0 < v) (hk : 0 < k) :
    mean (fun C : Column p s =>
      (if conditioned S x Y v w C then wordPart S C x else 0)^k) =
        (signedTotal z k S.card v w : ℝ) / den p k S.card := by
  simp only [weighted_grid S x Y hv hk,mean_div_const,mean_sum,mean_const_mul,
    cdf S x Y sep z hz hle,mul_div_assoc',← Finset.sum_div]
  simp only [signedTotal,den,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem one_eq (S : Visitors s) (x : Slot p) (hv : 0 < v) (hle : v ≤ S.card) :
    mean (atOne S x v) =
      (signedTotal (fun _ : Box p => 0) 1 S.card v 0 : ℝ) / den p 1 S.card := by
  have h := event_power S x (fun _ => False) (fun _ _ hh => hh) (fun _ => 0)
    (no_other x) (w := 0) hle hv (k := 1) (by decide)
  unfold atOne
  simpa [conditioned,matching] using h

theorem pair_eq (S : Visitors s) {x y : Slot p} (hs : Splits x y d)
    (hv : 0 < v) (hle : v+w ≤ S.card) (hk : 0 < k) :
    mean (fun C => (atTwo S x y v w C)^k) =
      (signedTotal (fun m : Box p => splitCount m d) k S.card v w : ℝ) /
        den p k S.card := by
  have h := event_power S x (fun u => u.1 = y)
    (fun _ ha hb => split_ne hs (ha.symm.trans hb)) _ (other_slot hs) hle hv hk
  simpa only [atTwo,conditioned,match_slot] using h

end Graft.Local
end
end
