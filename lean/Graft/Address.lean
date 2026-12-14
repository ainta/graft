module
public import Graft.Rank

@[expose] public section

/-!
# GP2 and GP3 addresses

The four fixed leading bytes, 17-byte public prefix and fields
`>BIBBHBB` form the 32-byte header. The structural address is a function
of the output position of the step, so its final byte for a chain is the
index of the step that has just been made.
-/

namespace Graft

namespace Bytes

def be (n x : ℕ) : Bytes := pack n ⟨x % 2^(8*n), Nat.mod_lt _ (by positivity)⟩

@[simp] theorem be_length (n x : ℕ) : (be n x).length = n := pack_length _ _

theorem be_inj {x y n : ℕ} (hx : x < 2^(8*n)) (hy : y < 2^(8*n)) (h : be n x = be n y) :
    x = y := by
  have he := congrArg (fun i : Bits (8*n) => i.val) (pack_injective n h)
  simpa only [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using he

theorem append_eq {x y a b : Bytes} (h : x.length = y.length) :
    x ++ a = y ++ b ↔ x = y ∧ a = b :=
  ⟨fun he => List.append_inj he h,fun ⟨hx,ha⟩ => by rw [hx,ha]⟩

@[simp] theorem append_pack {n : ℕ} {x y : Bits (8*n)} {a b : Bytes} :
    pack n x ++ a = pack n y ++ b ↔ x = y ∧ a = b := by
  rw [append_eq (by simp), (pack_injective n).eq_iff]

@[simp] theorem append_be {n x y : ℕ} {a b : Bytes} :
    be n x ++ a = be n y ++ b ↔ be n x = be n y ∧ a = b := append_eq (by simp)

@[simp] theorem append_label {p : Profile} {x y : Label p} {a b : Bytes} :
    label p x ++ a = label p y ++ b ↔ x = y ∧ a = b := by
  rw [append_eq (by simp), (label_injective p).eq_iff]

end Bytes

structure Address where
  role : ℕ
  index : ℕ
  x : ℕ
  y : ℕ
  heap : ℕ
  digit : ℕ
  step : ℕ
  deriving DecidableEq, Repr

namespace Address

open Bytes

def simple (role : ℕ) (index : ℕ := 0) : Address := ⟨role,index,0,0,0,0,0⟩

def Fits (a : Address) : Prop :=
  a.role < 256 ∧ a.index < 2^32 ∧ a.x < 256 ∧ a.y < 256 ∧
    a.heap < 2^16 ∧ a.digit < 256 ∧ a.step < 256

theorem simple_fits {r i : ℕ} (hr : r < 256) (hi : i < 2^32) :
    (simple r i).Fits := by
  simp only [Fits,simple]
  exact ⟨hr,hi,by decide,by decide,by decide,by decide,by decide⟩

def header (p : Profile) (tag : DomainTag) (a : Address) : Bytes :=
  [0x47,0x50,if p.eth then 3 else 2,UInt8.ofNat p.version] ++ pack 17 tag ++ be 1 a.role ++ be 4 a.index ++
    be 1 a.x ++ be 1 a.y ++ be 2 a.heap ++ be 1 a.digit ++ be 1 a.step

@[simp] theorem header_length (p : Profile) (tag : DomainTag) (a : Address) :
    (header p tag a).length = 32 := by simp [header]

theorem header_injective (p : Profile) {P Q : DomainTag} {a b : Address}
    (ha : a.Fits) (hb : b.Fits) (he : header p P a = header p Q b) :
    P = Q ∧ a = b := by
  obtain ⟨r,i,x,y,z,d,j⟩ := a
  obtain ⟨r',i',x',y',z',d',j'⟩ := b
  simp only [Fits] at ha hb
  obtain ⟨hr,hi,hx,hy,hz,hd,hj⟩ := ha
  obtain ⟨hr',hi',hx',hy',hz',hd',hj'⟩ := hb
  simp only [header,List.append_assoc,List.append_cancel_left_eq,append_pack,append_be] at he
  obtain ⟨hp,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := he
  exact ⟨hp,by rw [be_inj (n := 1) hr hr' h₁, be_inj (n := 4) hi hi' h₂,
    be_inj (n := 1) hx hx' h₃, be_inj (n := 1) hy hy' h₄, be_inj (n := 2) hz hz' h₅,
    be_inj (n := 1) hd hd' h₆, be_inj (n := 1) hj hj' h₇]⟩

end Address

namespace Pos

variable (p : Profile)

def address : Pos → Address
  | .guard i l o k x z =>
      ⟨11,i,l,o,2^(p.depth k)+x,p.L+k,p.guard k-(z+1)⟩
  | .node i l o d x z =>
      ⟨if z < p.edge d then 12 else 13,i,l,o,2^d+x,0,p.edge d-(z+1)⟩
  | .combine i h x => ⟨14,i,0,0,2^(p.u-h)+x,0,0⟩
  | .lower h x => ⟨24,x,1,h,0,0,0⟩
  | .chain i k z => ⟨21,i,0,k,0,0,p.wmax k-(z+1)⟩
  | .leaf i => ⟨22,i,0,0,0,0,0⟩
  | .upper h x => ⟨24,x,0,h,0,0,0⟩

theorem structural_role (v : Pos) :
    (address p v).role = 11 ∨ (address p v).role = 12 ∨ (address p v).role = 13 ∨
    (address p v).role = 14 ∨ (address p v).role = 21 ∨ (address p v).role = 22 ∨
    (address p v).role = 24 := by
  cases v <;> simp only [address] <;> try split
  all_goals norm_num

theorem heap_inj {x y d e : ℕ} (hx : x < 2^d) (hy : y < 2^e) (he : 2^d+x = 2^e+y) :
    d = e ∧ x = y := by
  have key {u v : ℕ} (h : u < v) : 2^u * 2 ≤ 2^v := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  have hd : d = e := le_antisymm
    (le_of_not_gt fun h => by have := key h; omega)
    (le_of_not_gt fun h => by have := key h; omega)
  subst e
  exact ⟨rfl,Nat.add_left_cancel he⟩

variable [Layout p]

theorem index_bound {i : ℕ} (hi : i < 2^p.h) : i < 2^32 :=
  hi.trans_le (Nat.pow_le_pow_right (by decide) (by have := Layout.height (p := p); omega))

theorem leaf_bound {i : ℕ} (hi : i < 2^p.a) : i < 2^32 :=
  index_bound p (hi.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

theorem address_fits {v : Pos} (hv : Valid p v) : (address p v).Fits := by
  have hu := Layout.firstMax (p := p)
  have hh := Layout.height (p := p)
  have ha := p.a_add
  have hd := Layout.digits (p := p)
  have hr := Layout.layersMax (p := p)
  have hl := Layout.levelsMax (p := p)
  have heap {x d : ℕ} (hx : x < 2^d) (hd : d ≤ 7) : 2^d+x < 2^16 := by
    have := Nat.pow_le_pow_right (by decide : 0<2) hd
    omega
  cases v with
  | guard i l o k x z =>
    obtain ⟨⟨hi,hL,ho⟩,hk,hx,hz⟩ := hv
    have ho' := p.owners_byte l
    have hg : p.guard k < 256 := p.bound_byte _
    simp only [address, Address.Fits]
    exact ⟨by decide,index_bound p hi,by omega,by omega,heap hx ((p.depth_le k).trans hl),
      by omega,by omega⟩
  | node i l o d x z =>
    obtain ⟨⟨hi,hL,ho⟩,hc,hx,hz⟩ := hv
    have ho' := p.owners_byte l
    have he := p.edge_byte d
    simp only [address, Address.Fits]
    exact ⟨by split <;> decide,index_bound p hi,by omega,by omega,
      heap hx (hc.trans hl),by decide,by omega⟩
  | combine i h x =>
    obtain ⟨hi,_,_,hx⟩ := hv
    simp only [address, Address.Fits]
    exact ⟨by decide,index_bound p hi,by decide,by decide,heap hx (by omega),by decide,by decide⟩
  | lower h x =>
    obtain ⟨_,hb,hx⟩ := hv
    simp only [address, Address.Fits]
    exact ⟨by decide,index_bound p (hx.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.sub_le _ _))),by decide,by omega,by decide,by decide,by decide⟩
  | chain i k z =>
    obtain ⟨hi,hk,hz⟩ := hv
    have hc := Layout.chains (p := p)
    have hw := p.wmax_byte k
    simp only [address, Address.Fits]
    exact ⟨by decide,leaf_bound p hi,by decide,by omega,by decide,by decide,by omega⟩
  | leaf i => exact Address.simple_fits (r := 22) (by decide) (leaf_bound p hv)
  | upper h x =>
    obtain ⟨_,hb,hx⟩ := hv
    simp only [address, Address.Fits]
    exact ⟨by decide,leaf_bound p (hx.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.sub_le _ _))),by decide,by omega,by decide,by decide,by decide⟩

set_option maxHeartbeats 1000000 in
theorem address_inj {v w : Pos} (hv : Valid p v) (hw : Valid p w)
    (nv : ¬Raw p v) (nw : ¬Raw p w) (h : address p v = address p w) : v = w := by
  cases v <;> cases w <;> simp only [address,Address.mk.injEq] at h
  all_goals try (exfalso; have ht := h.1; clear h; split at ht <;> contradiction)
  all_goals try (exfalso; have ht := h.1; contradiction)
  all_goals simp only [Valid,Raw] at hv hw nv nw
  all_goals try (first | exact False.elim (by omega) | simp only [Pos.guard.injEq,Pos.node.injEq,
    Pos.combine.injEq,Pos.lower.injEq,Pos.chain.injEq,Pos.leaf.injEq,Pos.upper.injEq]; omega)
  case guard.guard =>
    obtain ⟨_,rfl,rfl,rfl,he,hk,hz⟩ := h
    obtain rfl := Nat.add_left_cancel hk
    simp only [Pos.guard.injEq,true_and]
    omega
  case node.node =>
    obtain ⟨ht,rfl,rfl,rfl,he,_,hz⟩ := h
    obtain ⟨rfl,rfl⟩ := heap_inj hv.2.2.1 hw.2.2.1 he
    simp only [Pos.node.injEq,true_and]
    split_ifs at ht <;> omega
  case combine.combine =>
    have he := heap_inj hv.2.2.2 hw.2.2.2 h.2.2.2.2.1
    simp only [Pos.combine.injEq]
    omega
  case chain.chain =>
    obtain ⟨_,rfl,_,rfl,_,_,hz⟩ := h
    simp only [Pos.chain.injEq,true_and]
    omega

end Pos
end Graft
end
