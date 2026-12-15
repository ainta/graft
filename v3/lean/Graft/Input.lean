module
public import Graft.Address
public import Graft.Expansion
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# Typed hash inputs and their wire encoding

One minimal input type suffices for all honest algorithms. Byte strings
outside its image will retain their own independent oracle answers. In
particular an adversary is free to query malformed byte strings.
-/

namespace Graft

open scoped Classical

abbrev Site (p : Profile) := {v : Pos // Pos.Valid p v ∧ ¬Pos.Raw p v}

namespace Site

variable (p : Profile) [Layout p]

def vertex (s : Site p) : Vertex p := ⟨s.1,s.2.1⟩

theorem injective : Function.Injective (vertex p) := fun _ _ h => Subtype.ext (congrArg (fun v : Vertex p => v.val) h)

noncomputable instance fintype : Fintype (Site p) :=
  Fintype.ofInjective _ (injective p)

theorem addr (x y : Site p) (h : Pos.address p x.val = Pos.address p y.val) : x = y :=
  Subtype.ext (Pos.address_inj p x.2.1 y.2.1 x.2.2 y.2.2 h)

end Site

abbrev GraphIndex (p : Profile) := Bits p.h
abbrev LeafIndex (p : Profile) := Bits p.a
abbrev PublicKey (p : Profile) := DomainTag × Label p

abbrev Block (p : Profile) :=
  (s : Site p) × (Fin (Pos.children p s.val).length → Label p)

namespace Block

variable {p : Profile}

def values (b : Block p) : List (Label p) := List.ofFn b.2

@[simp] theorem length (b : Block p) :
    b.values.length = (Pos.children p b.1.val).length := List.length_ofFn

def ofList (s : Site p) (xs : List (Label p)) (h : xs.length = (Pos.children p s.val).length) :
    Block p := ⟨s,fun i => xs.get (i.cast h.symm)⟩

@[simp] theorem values_ofList (s : Site p) (xs : List (Label p)) (h) :
    (ofList s xs h).values = xs := by
  apply List.ext_getElem
  · rw [length]; exact h.symm
  · intros
    simp only [values,List.getElem_ofFn]
    rfl

theorem ext {x y : Block p} (hs : x.1 = y.1) (hv : values x = values y) : x = y := by
  obtain ⟨s,x⟩ := x
  obtain ⟨s',y⟩ := y
  dsimp only at hs
  subst s'
  exact congrArg (Sigma.mk s) (List.ofFn_injective hv)

end Block

noncomputable section

/-- The explicit fixed-length fields are represented by finite types. -/
inductive Input (p : Profile) [Layout p] where
  | derive (seed : Seed)
  | salt (tag : DomainTag) (seed : Seed) (m : Subject p)
  | trial (pk : PublicKey p) (m : Subject p) (s : Salt) (c : Counter)
  | pre (m : Message)
  | guards (tag : DomainTag) (i : GraphIndex p) (seed : Seed)
  | wots (tag : DomainTag) (i : LeafIndex p) (seed : Seed)
  | encode (tag : DomainTag) (i : LeafIndex p) (child : Label p) (c : Counter)
  | hash (tag : DomainTag) (b : Block p)
  deriving Fintype

namespace Input

variable {p : Profile} [Layout p]

def tag : Input p → DomainTag
  | .derive _ | .pre _ => 0
  | .salt t _ _ | .guards t _ _ | .wots t _ _ | .encode t _ _ _ | .hash t _ => t
  | .trial pk _ _ _ => pk.1

def addr : Input p → Address
  | .derive _ => .simple 1
  | .salt .. => .simple 2
  | .trial .. => .simple 3
  | .pre .. => .simple 4
  | .guards _ i _ => .simple 10 i.val
  | .wots _ i _ => .simple 20 i.val
  | .encode _ i _ _ => .simple 23 i.val
  | .hash _ b => Pos.address p b.1.val

set_option exponentiation.threshold 512 in
def body : Input p → Bytes
  | .derive s | .guards _ _ s | .wots _ _ s => Bytes.pack 32 s
  | .salt _ s m => Bytes.pack 32 s ++ Bytes.pack p.msgBytes m
  | .trial pk m s c =>
      Bytes.label p pk.2 ++ Bytes.pack p.msgBytes m ++ Bytes.pack 24 s ++ Bytes.pack 4 c
  | .pre m => Bytes.message m
  | .encode _ _ child c => Bytes.label p child ++ Bytes.pack 4 c
  | .hash _ b => Bytes.labels p b.values

def bytes (q : Input p) : Bytes := Address.header p q.tag q.addr ++ q.body

inductive Kind where
  | derive | salt | trial | pre | guards | wots | encode | hash
  deriving DecidableEq

def kind : Input p → Kind
  | .derive .. => .derive
  | .salt .. => .salt
  | .trial .. => .trial
  | .pre .. => .pre
  | .guards .. => .guards
  | .wots .. => .wots
  | .encode .. => .encode
  | .hash .. => .hash

def classified : ℕ → Kind
  | 1 => .derive
  | 2 => .salt
  | 3 => .trial
  | 4 => .pre
  | 10 => .guards
  | 20 => .wots
  | 23 => .encode
  | _ => .hash

theorem classification (q : Input p) : classified q.addr.role = q.kind := by
  cases q with
  | hash _ b =>
    simp only [addr,kind]
    rcases Pos.structural_role p b.1.val with h|h|h|h|h|h|h <;> rw [h] <;> rfl
  | _ => rfl

def usesX : Input p → Bool
  | .derive .. | .encode .. | .hash .. => false
  | .trial .. => !decide p.eth
  | _ => true

/-- Length in bytes of a SHAKE256 reply. -/
def read : Input p → ℕ
  | .salt .. => 24
  | .trial .. => if p.eth then 0 else 48
  | .pre .. => 48
  | .guards .. => (Expansion.blocks p).length * p.width
  | .wots .. => p.z * p.width
  | _ => 0

/-- Separate the two sponges even on identical input byte strings. -/
def wire (q : Input p) : Bytes ⊕ Bytes :=
  if q.usesX then .inr q.bytes else .inl q.bytes

theorem read_bound (q : Input p) : q.read ≤ Expansion.maxBytes := by
  cases q <;> simp only [read]
  case trial => split <;> decide
  case guards => exact Expansion.guard_size _
  case wots => exact Expansion.chain_size _
  all_goals decide

theorem addr_fits (q : Input p) : q.addr.Fits := by
  cases q with
  | guards t i s => exact Address.simple_fits (r := 10) (by decide) (Pos.index_bound p i.isLt)
  | wots t i s => exact Address.simple_fits (r := 20) (by decide) (Pos.leaf_bound p i.isLt)
  | encode t i _ _ => exact Address.simple_fits (r := 23) (by decide) (Pos.leaf_bound p i.isLt)
  | hash _ b => exact Pos.address_fits p b.1.property.1
  | _ => simp only [addr]; apply Address.simple_fits <;> decide

theorem same_fields {x y : Input p} (h : x.bytes = y.bytes) :
    x.tag = y.tag ∧ x.addr = y.addr ∧ x.body = y.body := by
  have he := List.append_inj h (by simp)
  have ha := Address.header_injective p (addr_fits x) (addr_fits y) he.1
  exact ⟨ha.1,ha.2,he.2⟩

theorem wire_of_bytes (inj : Function.Injective (bytes (p := p))) :
    Function.Injective (wire (p := p)) := by
  intro x y h
  apply inj
  unfold wire at h
  split at h <;> split at h <;> simp_all only [Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq]

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 1200000 in
theorem bytes_injective : Function.Injective (bytes (p := p)) := by
  intro x y h
  obtain ⟨ht,ha,hb⟩ := same_fields h
  have hk := congrArg (fun a : Address => classified a.role) ha
  simp only [classification] at hk
  cases x <;> cases y <;> simp only [kind,reduceCtorEq] at hk
  case derive.derive => exact congrArg derive (Bytes.pack_injective 32 hb)
  case salt.salt =>
    simp only [tag,body, Bytes.append_pack] at ht hb
    simp only [Input.salt.injEq]
    exact ⟨ht,hb.1,Bytes.pack_injective p.msgBytes hb.2⟩
  case trial.trial =>
    simp only [tag,body,List.append_assoc,Bytes.append_label,Bytes.append_pack] at ht hb
    simp only [Input.trial.injEq]
    exact
      ⟨Prod.ext ht hb.1,hb.2.1,hb.2.2.1,Bytes.pack_injective 4 hb.2.2.2⟩
  case pre.pre => exact congrArg pre (Bytes.message_injective hb)
  case guards.guards =>
    simp only [Input.guards.injEq]
    exact ⟨ht,Fin.ext (congrArg Address.index ha),
      Bytes.pack_injective 32 hb⟩
  case wots.wots =>
    simp only [Input.wots.injEq]
    exact ⟨ht,Fin.ext (congrArg Address.index ha),
      Bytes.pack_injective 32 hb⟩
  case encode.encode =>
    simp only [body,Bytes.append_label] at hb
    simp only [Input.encode.injEq]
    exact ⟨ht,Fin.ext (congrArg Address.index ha),hb.1,
      Bytes.pack_injective 4 hb.2⟩
  case hash.hash =>
    simp only [Input.hash.injEq]
    exact ⟨ht,Block.ext (Site.addr p _ _ ha)
      (Bytes.labels_injective p Layout.bits hb)⟩

theorem wire_injective : Function.Injective (wire (p := p)) := wire_of_bytes bytes_injective

end Input
end
end Graft
end
