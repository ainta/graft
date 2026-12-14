module
public import Graft.Algo

@[expose] public section

/-!
# Verification subcircuits

Each circuit has a prescribed output under the honest label assignment.
It reads a family of supplied points in the proof. At a structural hash,
forcing the payload means that a call hitting the prescribed label
used exactly the prescribed children and that those children were
available. Under this local condition, a matching, available output
forces every supplied point to be both correct and available.
-/

noncomputable section
namespace Graft

open Expansion leanSphincs.Transfer
open scoped Classical

abbrev Labels (p : Profile) := Pos → Label p
abbrev Test (p : Profile) := Pos → Label p → Prop

variable {p : Profile} [Layout p]

def pointsAt (L : Labels p) (vs : List Pos) (i : Fin vs.length) : Label p :=
  L (vs.get i)

def honest (L : Labels p) : Test p := fun v y => y = L v
def known (L : Labels p) (A : Pos → Prop) : Test p := fun v y => y = L v ∧ A v

def prescribed (L : Labels p) (s : Site p) : Block p :=
  ⟨s,pointsAt L (Pos.children p s.val)⟩

@[simp] theorem Block.values_prescribed (L : Labels p) (s : Site p) :
    (prescribed L s).values = (Pos.children p s.val).map L := by
  apply List.ext_getElem
  · rw [List.length_map, Block.length]
    rfl
  · intros
    simp only [values,prescribed,List.getElem_ofFn,List.getElem_map,pointsAt]
    rfl

def Prescribed (t : DomainTag) (L : Labels p) (H : Table p) : Prop :=
  ∀ s : Site p, (digest p).get (H (.hash t (prescribed L s))) = L s.val

def Forced (t : DomainTag) (L : Labels p) (A : Pos → Prop) (H : Table p)
    (qs : List (Input p)) : Prop :=
  ∀ b : Block p, Input.hash t b ∈ qs →
    (digest p).get (H (.hash t b)) = L b.1.val →
    b = prescribed L b.1 ∧ ∀ v ∈ Pos.children p b.1.val, A v

theorem Forced.mono {t : DomainTag} {L : Labels p} {A : Pos → Prop} {H : Table p}
    {xs ys : List (Input p)} (f : Forced t L A H ys) (h : xs ⊆ ys) : Forced t L A H xs :=
  fun b hb => f b (h hb)

structure Circuit (p : Profile) [Layout p] (X : Type) (goal : Labels p → X)
    (available : (Pos → Prop) → Prop) where
  run : DomainTag → Algo p X
  cost : ℕ
  holds : Test p → Prop
  bound : ∀ t, Bounded (run t) cost
  traced : ∀ t H, (traceH H (run t)).length = cost
  complete : ∀ t L H, Prescribed t L H → holds (honest L) → eval H (run t) = goal L
  reverse : ∀ t L A H, Forced t L A H (traceH H (run t)) →
    eval H (run t) = goal L → available A → holds (known L A)

abbrev Frame (p : Profile) [Layout p] (v : Pos) :=
  Circuit p (Label p) (fun L => L v) (fun A => A v)

abbrev Forest (p : Profile) [Layout p] (vs : List Pos) :=
  Circuit p (Fin vs.length → Label p) (fun L => pointsAt L vs) (fun A => ∀ v ∈ vs, A v)

variable {v : Pos} {vs : List Pos}

def Frame.point (v : Pos) (y : Label p) : Frame p v where
  run _ := pure y
  cost := 0
  holds P := P v y
  bound _ := bounded_pure y
  traced _ _ := by simp
  complete _ _ _ _ h := h
  reverse _ _ _ _ _ he ha := ⟨he,ha⟩

def Forest.nil : Forest p [] where
  run _ := pure Fin.elim0
  cost := 0
  holds _ := True
  bound _ := bounded_pure _
  traced _ _ := by simp
  complete _ _ _ _ _ := by funext i; exact Fin.elim0 i
  reverse _ _ _ _ _ _ _ := trivial

def Forest.consVec (v : Pos) (vs : List Pos) (x : Label p) (xs : Fin vs.length → Label p) :
    Fin (v::vs).length → Label p := Fin.cons x xs

@[simp] theorem Forest.consVec_points (v : Pos) (vs : List Pos) (L : Labels p) :
    consVec v vs (L v) (pointsAt L vs) = pointsAt L (v::vs) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [consVec,Fin.cons_succ]
    rfl

theorem Forest.consVec_inj (v : Pos) (vs : List Pos) (L : Labels p)
    (x : Label p) (xs : Fin vs.length → Label p)
    (h : consVec v vs x xs = pointsAt L (v::vs)) :
    x = L v ∧ xs = pointsAt L vs := by
  rw [← consVec_points] at h
  constructor
  · exact congrFun h 0
  · funext j
    simpa only [consVec,Fin.cons_succ] using congrFun h j.succ

def Forest.cons (x : Frame p v) (xs : Forest p vs) : Forest p (v::vs) where
  run t := x.run t >>= fun y => consVec v vs y <$> xs.run t
  cost := x.cost + xs.cost
  holds P := x.holds P ∧ xs.holds P
  bound t := (x.bound t).bind fun _ => isWeightBound_map _ (xs.bound t)
  traced t H := by rw [traceH_bind,traceH_map,List.length_append,x.traced,xs.traced]
  complete t L H hp hx := by
    rw [eval_bind,eval_map,x.complete t L H hp hx.1,xs.complete t L H hp hx.2]
    exact consVec_points v vs L
  reverse t L A H hf he ha := by
    rw [traceH_bind,traceH_map] at hf
    rw [eval_bind,eval_map] at he
    obtain ⟨hx,hxs⟩ := consVec_inj v vs L _ _ he
    exact ⟨x.reverse t L A H (hf.mono (List.subset_append_left _ _)) hx (ha v List.mem_cons_self),
      xs.reverse t L A H (hf.mono (List.subset_append_right _ _)) hxs
        (fun u hu => ha u (List.mem_cons_of_mem _ hu))⟩

def Frame.join (s : Site p) (xs : Forest p (Pos.children p s.val)) : Frame p s.val where
  run t := xs.run t >>= fun ys => (digest p).get <$> ask (.hash t ⟨s,ys⟩)
  cost := xs.cost + 1
  holds := xs.holds
  bound t := (xs.bound t).bind fun _ => isWeightBound_map _ (bounded_ask _)
  traced t H := by
    rw [traceH_bind,traceH_map,traceH_ask,List.length_append,xs.traced]
    rfl
  complete t L H hp hx := by
    rw [eval_bind,eval_map,eval_ask,hash_view,xs.complete t L H hp hx]
    exact hp s
  reverse t L A H hf he _ := by
    rw [traceH_bind,traceH_map,traceH_ask] at hf
    rw [eval_bind,eval_map,eval_ask,hash_view] at he
    obtain ⟨hy,ha⟩ := hf ⟨s,eval H (xs.run t)⟩
      (List.mem_append_right _ List.mem_cons_self) he
    have hs : eval H (xs.run t) = pointsAt L (Pos.children p s.val) := by
      unfold prescribed at hy
      exact eq_of_heq (Sigma.mk.inj hy).2
    exact xs.reverse t L A H (hf.mono (List.subset_append_left _ _)) hs ha

def Frame.make (v : Pos) (hv : Pos.Valid p v) (hn : ¬Pos.Raw p v) (xs : Forest p vs)
    (he : Pos.children p v = vs) : Frame p v :=
  join ⟨v,hv,hn⟩ (he.symm ▸ xs)

@[simp] theorem Frame.make_cost (v : Pos) (hv : Pos.Valid p v) (hn : ¬Pos.Raw p v)
    (xs : Forest p vs) (he : Pos.children p v = vs) :
    (make v hv hn xs he).cost = xs.cost + 1 := by subst vs; rfl

@[simp] theorem Frame.make_holds (v : Pos) (hv : Pos.Valid p v) (hn : ¬Pos.Raw p v)
    (xs : Forest p vs) (he : Pos.children p v = vs) (P : Test p) :
    (make v hv hn xs he).holds P ↔ xs.holds P := by subst vs; rfl

@[simp] theorem Frame.point_cost (v : Pos) (y : Label p) : (point v y).cost = 0 := rfl
@[simp] theorem Frame.point_holds (v : Pos) (y : Label p) (P : Test p) :
    (point v y).holds P ↔ P v y := Iff.rfl

@[simp] theorem Forest.nil_cost : (nil (p:=p)).cost = 0 := rfl
@[simp] theorem Forest.nil_holds (P : Test p) : (nil (p:=p)).holds P := trivial
@[simp] theorem Forest.cons_cost (x : Frame p v) (xs : Forest p vs) :
    (cons x xs).cost = x.cost + xs.cost := rfl
@[simp] theorem Forest.cons_holds (x : Frame p v) (xs : Forest p vs) (P : Test p) :
    (cons x xs).holds P ↔ x.holds P ∧ xs.holds P := Iff.rfl

end Graft
end
end
