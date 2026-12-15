module
public import Graft.LocalPacket

@[expose] public section

/-! Soundness of the finite check used for the three concrete tables. -/

namespace Graft.Local.Pack
open PathMean leanSphincs.MultiUser.Cover

def checkFields (pos neg : ℕ) (A : ℕ → ℕ → ℕ → ℕ) :=
  (List.range 8).all fun j =>
    (List.range (j+1)).all fun v =>
      (List.range (j+1-(v+1)+1)).all fun w =>
        let i := index (j+1) (v+1) w
        field pos i == field neg i + Nat.choose 8 (j+1) * A (j+1) (v+1) w

def check (p : Profile) (k d : ℕ) (A : ℕ → ℕ → ℕ → ℕ) :=
  checkFields (packet p k d true) (packet p k d false) A

def alone (B : ℕ → ℕ → ℕ) (j v w : ℕ) :=
  if w = 0 then B j v else 0

variable {p : Profile} [SmallGrid p] {k d j v w : ℕ}

theorem check_sound (A : ℕ → ℕ → ℕ → ℕ) (h : check p k d A = true)
    (hk : k = 1 ∨ k = 2) (hj : j ≤ 8) (hv : 0 < v) (hle : v+w ≤ j) :
    signedTotal (fun m : Box p => splitCount m d) k j v w = (A j v w : ℤ) := by
  apply certified d hk hj hle
  simp only [check,checkFields,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  exact h j (by omega) v (by omega) w (by omega)

theorem single_sound (B : ℕ → ℕ → ℕ)
    (h : check p 1 p.L (alone B) = true)
    (hj : j ≤ 8) (hv : 0 < v) (hle : v ≤ j) :
    signedTotal (fun _ : Box p => 0) 1 j v 0 = (B j v : ℤ) := by
  have hs (m : Box p) : splitCount m p.L = 0 := by simp [splitCount]
  simpa only [hs,alone,ite_true] using
    (check_sound _ h (Or.inl rfl) hj hv (w := 0) hle)

theorem law (B : ℕ → ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (ho : check p 1 p.L (alone B) = true)
    (hp : ∀ k d, (k = 1 ∨ k = 2) → d < p.L → check p k d (A k d) = true) :
    LocalLaw p (tableFrom p B A) 8 8 where
  one S x v hj hv hle := by
    rw [one_eq S x hv hle,single_sound B ho hj hv hle,Int.cast_natCast]
    exact le_rfl
  pair S x y d k v w hs hk hj hv hle := by
    rw [pair_eq S hs hv hle (by omega),check_sound _ (hp k d hk hs.1) hk hj hv hle,
      Int.cast_natCast]
    exact le_rfl

end Graft.Local.Pack
end
