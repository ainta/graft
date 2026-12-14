module
public import Graft.Rows
@[expose] public section
/-! # Soundness of all five local rows -/
open leanSphincs.MultiUser.Cover
noncomputable section
namespace Graft.PathMean
variable {p : Profile} {s J K : ℕ} [Nonempty (Word p)] {A : LocalTable} {B : Roots}

theorem first_step (hA : LocalLaw p A J K) (S : Visitors s) (x : Slot p)
    (hj : S.card ≤ K) (F : Vector) (hf : ∀ i, 0 ≤ F i) :
    mean (fun C => wordPart S C x * F (atSlot C x).card) ≤
      mulRow A S.card (out1 (2^p.L) F (s-S.card)) := by
  simp only [one_part S _ x,Finset.sum_mul,mean_sum,mulRow]
  refine Finset.sum_le_sum fun v hv => ?_
  have e := mem_pos.mp hv
  rw [slot_factor (uses_one S x v) x v F (fun _ hc => atOne_support hc)]
  exact mul_le_mul_of_nonneg_right (hA.one S x v hj e.1 e.2) (out1_nonneg _ _ hf _)

theorem diag_step (hA : LocalLaw p A J K) (hL : 0 < p.L) (S : Visitors s) (x : Slot p)
    (hj : S.card ≤ J) (F : Vector) (hf : ∀ i, 0 ≤ F i) :
    mean (fun C => wordPart S C x ^ 2 * F (atSlot C x).card) ≤
      diagRow A S.card (out1 (2^p.L) F (s-S.card)) := by
  obtain ⟨y,hxy⟩ := exists_other x hL
  simp only [one_square S _ x y (Graft.Local.split_ne hxy),Finset.sum_mul,mean_sum,diagRow]
  refine Finset.sum_le_sum fun z hz => ?_
  have e := mem_moves.mp hz
  have hu : Uses S (fun C => atTwo S x y z.1 z.2 C ^ 2) := by
    intro C D h
    exact congrArg (fun a : ℝ => a^2) (uses_two S x y z.1 z.2 C D h)
  rw [slot_factor hu x z.1 F (fun C hc => (atTwo_support
    (show atTwo S x y z.1 z.2 C ≠ 0 from fun h => hc (by simp [h]))).1)]
  exact mul_le_mul_of_nonneg_right (hA.pair S x y 0 2 _ _ hxy (Or.inr rfl) hj e.1 e.2)
    (out1_nonneg _ _ hf _)

theorem split_step (hA : LocalLaw p A J K) (hB : RootLaw A B p.L J)
    (S : Visitors s) (x y : Slot p) {d : ℕ} (hd : Splits x y d)
    (hj : S.card ≤ J) (F : Matrix) (hf : ∀ i k, 0 ≤ F i k) :
    mean (fun C => wordPart S C x * wordPart S C y *
      F (atSlot C x).card (atSlot C y).card) ≤
      splitRow B d S.card (out2 (2^p.L) F (s-S.card)) := by
  have hxy := Graft.Local.split_ne hd
  have hyx : Splits y x d := ⟨hd.1,hd.2.1.symm,Ne.symm hd.2.2⟩
  simp only [diff_product S _ x y hxy,Finset.sum_mul,mean_sum,splitRow]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
  obtain ⟨h3,h4⟩ := mem_moves.mp h1
  have hu := (uses_two S x y z.1 z.2).mul (uses_two S y x z.2 z.1)
  rw [Finset.union_idempotent] at hu
  rw [pair_factor hu x y hxy z.1 z.2 F (fun _ hc =>
    atTwo_support (left_ne_zero_of_mul hc))]
  apply mul_le_mul_of_nonneg_right _ (out2_nonneg _ _ hf _ _)
  obtain ⟨hn,hs⟩ := hB d S.card _ _ hd.1 hj h3 h2 h4
  have ax := hA.pair S x y _ 2 _ _ hd (Or.inr rfl) hj h3 h4
  have ay := hA.pair S y x _ 2 z.2 z.1 hyx (Or.inr rfl) hj h2 (by omega)
  have posx : 0 ≤ mean (fun C => atTwo S x y z.1 z.2 C ^ 2) := mean_nonneg fun _ => sq_nonneg _
  have posy : 0 ≤ mean (fun C => atTwo S y x z.2 z.1 C ^ 2) := mean_nonneg fun _ => sq_nonneg _
  have he := (cauchy_mean (atTwo S x y z.1 z.2) (atTwo S y x z.2 z.1)).trans
    ((mul_le_mul ax ay posy (posx.trans ax)).trans hs)
  exact le_of_sq_le_sq he hn

theorem common_step (hA : LocalLaw p A J K) (S T : Visitors s) (hd : Disjoint S T)
    (x : Slot p) (hj : S.card ≤ K) (hk : T.card ≤ K) (F : Vector) (hf : ∀ i, 0 ≤ F i) :
    mean (fun C => wordPart S C x * wordPart T C x * F (atSlot C x).card) ≤
      commonRow A S.card T.card (out1 (2^p.L) F (s-(S.card+T.card))) := by
  simp only [one_part S _ x,one_part T _ x,Finset.sum_mul,Finset.mul_sum,mean_sum,commonRow]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v hv => ?_
  refine Finset.sum_le_sum fun w hw => ?_
  have av := hA.one S x v hj (mem_pos.mp hv).1 (mem_pos.mp hv).2
  have aw := hA.one T x w hk (mem_pos.mp hw).1 (mem_pos.mp hw).2
  rw [slot_factor ((uses_one S x v).mul (uses_one T x w)) x (v+w) F (fun C hc => by
    rw [visits_union _ _ hd, atOne_support (left_ne_zero_of_mul hc),
      atOne_support (right_ne_zero_of_mul hc)]),Finset.card_union_of_disjoint hd,
      (uses_one S x v).mean_mul (uses_one T x w) hd]
  exact mul_le_mul_of_nonneg_right (mul_le_mul av aw (mean_nonneg (atOne_nonneg T x w))
    ((mean_nonneg (atOne_nonneg S x v)).trans av)) (out1_nonneg _ _ hf _)

theorem separate_step (hA : LocalLaw p A J K) (S T : Visitors s) (hst : Disjoint S T)
    (x y : Slot p) {d : ℕ} (hd : Splits x y d) (hj : S.card ≤ J) (hk : T.card ≤ J)
    (F : Matrix) (hf : ∀ i k, 0 ≤ F i k) :
    mean (fun C => wordPart S C x * wordPart T C y *
      F (atSlot C x).card (atSlot C y).card) ≤
      separateRow A d S.card T.card (out2 (2^p.L) F (s-(S.card+T.card))) := by
  have hxy := Graft.Local.split_ne hd
  have hyx : Splits y x d := ⟨hd.1,hd.2.1.symm,Ne.symm hd.2.2⟩
  simp only [two_part S _ x y hxy,two_part T _ y x (Ne.symm hxy),
    Finset.sum_mul,Finset.mul_sum,mean_sum,separateRow]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z hz => ?_
  refine Finset.sum_le_sum fun e he => ?_
  have az := hA.pair S x y d 1 z.1 z.2 hd (Or.inl rfl) hj (mem_moves.mp hz).1 (mem_moves.mp hz).2
  have ae := hA.pair T y x d 1 e.1 e.2 hyx (Or.inl rfl) hk (mem_moves.mp he).1 (mem_moves.mp he).2
  simp only [pow_one] at az ae
  have f := uses_two S x y z.1 z.2
  have g := uses_two T y x e.1 e.2
  rw [pair_factor (f.mul g) x y hxy (z.1+e.2) (z.2+e.1) F (fun C hc => by
    have h₁ := atTwo_support (left_ne_zero_of_mul hc)
    have h₂ := atTwo_support (right_ne_zero_of_mul hc)
    rw [visits_union _ _ hst,visits_union _ _ hst,h₁.1,h₂.2,h₁.2,h₂.1]
    exact ⟨rfl,rfl⟩),Finset.card_union_of_disjoint hst,f.mean_mul g hst]
  exact mul_le_mul_of_nonneg_right (mul_le_mul az ae (mean_nonneg (atTwo_nonneg T y x _ _))
    ((mean_nonneg (atTwo_nonneg S x y _ _)).trans az)) (out2_nonneg _ _ hf _ _)

end Graft.PathMean
end
