module
public import Graft.Position

@[expose] public section

/-!
# Acyclic evaluation and a finite set of sites

The rank is for evaluation only. All predecessors are strictly earlier.
The bounding boxes below are used for cardinality bounds, so unused
coordinates of the boxes need never be evaluated.
-/

namespace Graft
open scoped Classical
namespace Pos

variable (p : Profile)

/-- Gaps leave room for all allowed depths and digits. -/
def rank : Pos → ℕ
  | .guard _ _ _ _ _ z => 255-z
  | .node _ l _ d _ z => (p.r-l)*4096 + (p.L-d)*256 + (255-z)
  | .combine _ h _ => p.r*4096 + 2048 + h
  | .lower h _ => p.r*4096 + 2304 + h
  | .chain _ _ z => 255-z
  | .leaf _ => 256
  | .upper h _ => 256+h

theorem top_rank (h x : ℕ) : rank p (top h x) = 256+h := by
  unfold top
  split <;> simp_all [rank]

theorem combined_rank [Layout p] (i h x : ℕ) :
    rank p (combined i h x) ≤ p.r*4096+2048+h := by
  have hl := Layout.levelsMax (p := p)
  unfold combined
  split <;> simp only [start,rank] <;> omega

theorem bottom_rank [Layout p] (h x : ℕ) :
    rank p (bottom p h x) ≤ p.r*4096+2304+h := by
  have hu := Layout.firstMax (p := p)
  have hg := combined_rank p x p.u 0
  unfold bottom graph
  split
  · apply hg.trans; omega
  · simp only [rank]; omega

theorem children_rank [Layout p] {v : Pos} (hv : Valid p v) {w : Pos}
    (hw : w ∈ children p v) : rank p w < rank p v := by
  have hl := Layout.levelsMax (p := p)
  cases v with
  | guard i l o k x z =>
    have he : p.guard k < 256 := p.bound_byte _
    simp only [children] at hw
    split at hw
    · obtain rfl := List.mem_singleton.mp hw
      simp only [rank]; omega
    · contradiction
  | node i l o d x z =>
    obtain ⟨hg,hd,hx,hz⟩ := hv
    have hr := hg.2.1
    have hb := p.edge_byte d
    simp only [children] at hw
    split at hw
    · obtain rfl := List.mem_singleton.mp hw
      simp only [rank]; omega
    · rcases List.mem_append.mp hw with hw|hw
      · obtain ⟨k,_,_,rfl⟩ := (guards_mem p).mp hw
        simp only [rank]; omega
      · unfold descend at hw
        split at hw
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
          rcases hw with rfl|rfl <;> simp only [rank] <;> omega
        · split at hw
          · obtain rfl := List.mem_singleton.mp hw
            simp only [start,rank]; omega
          · contradiction
  | combine i h x =>
    have hh := hv.2.1
    simp only [children,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;>
      exact lt_of_le_of_lt (combined_rank p _ _ _) (by simp only [rank]; omega)
  | lower h x =>
    have hh := hv.1
    simp only [children,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;>
      exact lt_of_le_of_lt (bottom_rank p _ _) (by simp only [rank]; omega)
  | chain i k z =>
    have he := p.wmax_byte k
    simp only [children] at hw
    split at hw
    · obtain rfl := List.mem_singleton.mp hw
      simp only [rank]; omega
    · contradiction
  | leaf i =>
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hw
    exact Nat.lt_succ_self 255
  | upper h x =>
    have hh := hv.1
    simp only [children,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> rw [top_rank,rank] <;> omega

theorem rank_lt [Layout p] {v : Pos} (hv : Valid p v) : rank p v < 2^21 := by
  have hl := Layout.levelsMax (p := p)
  have hr := Layout.layersMax (p := p)
  have hu := Layout.firstMax (p := p)
  have h₁ := Layout.upper (p := p)
  have h₂ := Layout.height (p := p)
  have h₃ := p.a_add
  cases v <;> simp only [Valid] at hv <;> simp only [rank] <;> omega

abbrev GBox := Bits p.h × Fin p.r × Fin p.ownerBound × Fin p.g × Bits p.L × Fin p.capBound
abbrev NBox := Bits p.h × Fin p.r × Fin p.ownerBound × Fin (p.L+1) × Bits p.L × Fin p.capBound
abbrev CBox := Bits p.h × Fin (p.u+1) × Bits p.u
abbrev BBox := Fin (p.b+1) × Bits p.h
abbrev WBox := Bits p.a × Fin p.z × Fin 256
abbrev UBox := Fin (p.a+1) × Bits p.a
abbrev Box := GBox p ⊕ NBox p ⊕ CBox p ⊕ BBox p ⊕ WBox p ⊕ Bits p.a ⊕ UBox p

/-- Positions can be enumerated by bounded boxes, not relying on the
size of a hash or on an absence of collisions. -/
def unpack : Box p → Pos
  | .inl (i,l,o,k,x,z) => .guard i l o k x z
  | .inr (.inl (i,l,o,d,x,z)) => .node i l o d x z
  | .inr (.inr (.inl (i,h,x))) => .combine i h x
  | .inr (.inr (.inr (.inl (h,x)))) => .lower h x
  | .inr (.inr (.inr (.inr (.inl (i,k,z))))) => .chain i k z
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .leaf i
  | .inr (.inr (.inr (.inr (.inr (.inr (h,x)))))) => .upper h x

def pack [Layout p] : (v : Pos) → Valid p v → Box p
  | .guard i l o k x z, ⟨⟨hi,hl,ho⟩,hk,hx,hz⟩ =>
    .inl (⟨i,hi⟩, ⟨l,hl⟩, ⟨o,ho.trans_le (p.owners_le l)⟩, ⟨k,hk⟩,
      ⟨x,hx.trans_le (Nat.pow_le_pow_right (by decide) (p.depth_le k))⟩,
      ⟨z,lt_of_le_of_lt hz (p.bound_lt _)⟩)
  | .node i l o d x z, ⟨⟨hi,hl,ho⟩,hd,hx,hz⟩ =>
    .inr (.inl (⟨i,hi⟩, ⟨l,hl⟩, ⟨o,ho.trans_le (p.owners_le l)⟩, ⟨d,Nat.lt_succ_of_le hd⟩,
      ⟨x,hx.trans_le (Nat.pow_le_pow_right (by decide) hd)⟩,
      ⟨z,lt_of_le_of_lt hz (p.edge_lt d)⟩))
  | .combine i h x, ⟨hi,_,hu,hx⟩ =>
    .inr (.inr (.inl (⟨i,hi⟩,⟨h,Nat.lt_succ_of_le hu⟩,
      ⟨x,hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩)))
  | .lower h x, ⟨_,hb,hx⟩ =>
    .inr (.inr (.inr (.inl (⟨h,Nat.lt_succ_of_le hb⟩,
      ⟨x,hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩))))
  | .chain i k z, ⟨hi,hk,hz⟩ =>
    .inr (.inr (.inr (.inr (.inl (⟨i,hi⟩,⟨k,hk⟩,⟨z,lt_of_le_of_lt hz (p.wmax_byte k)⟩)))))
  | .leaf i, hi => .inr (.inr (.inr (.inr (.inr (.inl ⟨i,hi⟩)))))
  | .upper h x, ⟨_,ha,hx⟩ =>
    .inr (.inr (.inr (.inr (.inr (.inr (⟨h,Nat.lt_succ_of_le ha⟩,
      ⟨x,hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩))))))

theorem unpack_pack [Layout p] (v : Pos) (hv : Valid p v) : unpack p (pack p v hv) = v := by
  cases v <;> rfl

end Pos

abbrev Vertex (p : Profile) := {v : Pos // Pos.Valid p v}

namespace Vertex

variable (p : Profile) [Layout p]

def box (v : Vertex p) := Pos.pack p v.1 v.2

theorem box_inj : Function.Injective (box p) := by
  rintro ⟨v,hv⟩ ⟨w,hw⟩ h
  exact Subtype.ext ((Pos.unpack_pack p v hv).symm.trans
    ((congrArg (Pos.unpack p) h).trans (Pos.unpack_pack p w hw)))

noncomputable instance fintype : Fintype (Vertex p) := Fintype.ofInjective _ (box_inj p)

theorem count : Fintype.card (Vertex p) ≤ Fintype.card (Pos.Box p) :=
  Fintype.card_le_of_injective _ (box_inj p)

end Vertex

/-- Upper bound on the number of positions in one key. -/
def sites (p : Profile) :=
  2^p.h * (p.r * (p.ownerBound * (p.g * (2^p.L * p.capBound)))) +
  (2^p.h * (p.r * (p.ownerBound * ((p.L+1) * (2^p.L * p.capBound)))) +
   (2^p.h * ((p.u+1) * 2^p.u) +
    ((p.b+1) * 2^p.h +
     (2^p.a * (p.z * 256) + (2^p.a + (p.a+1) * 2^p.a)))))

theorem sites_bound (p : Profile) [Layout p] : Fintype.card (Vertex p) ≤ sites p := by
  apply (Vertex.count p).trans
  simp only [sites,Pos.Box,Pos.GBox,Pos.NBox,Pos.CBox,Pos.BBox,Pos.WBox,Pos.UBox,
    Bits,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,le_refl]

end Graft
end
