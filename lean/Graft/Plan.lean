module
public import Graft.Book

@[expose] public section

/-!
# The complete plan and the visible history

A comparison run grants a route also for a failed search, using its own
independent dummy. This only enlarges the set of visible positions. Each
key's planned quota is independent and uniform, even though the order
in which real subjects are associated with those slots is adaptive.
-/

noncomputable section
namespace Graft
open Pos Expansion Vault leanSphincs.MultiUser.Cover
open scoped Classical

variable {p : Profile} [Layout p] {n r : ℕ}

namespace World

variable (w : World p n) (P : Past p n) (u : Fin n)

def pad (j : Subject p) : Challenge p :=
  Search.fill (Vault.route w.K u j) (w.dummy u j)

def hist : History p :=
  let b := book w.H P u
  List.ofFn fun j : Fin b.val.length => w.pad u ⟨j.val,j.isLt.trans_le (Book.bound b)⟩

theorem hist_mem {a : Challenge p} :
    a ∈ w.hist P u ↔ ∃ j : Subject p,
      j.val < (book w.H P u).val.length ∧ w.pad u j = a := by
  rw [hist,List.mem_ofFn]
  exact ⟨fun ⟨j,hj⟩ => ⟨_,j.isLt,hj⟩,fun ⟨j,hj,he⟩ => ⟨⟨j.val,hj⟩,he⟩⟩

theorem hist_mono {P P' : Past p n} (h : P <+: P') : w.hist P u ⊆ w.hist P' u := by
  intro a ha
  obtain ⟨j,hj,he⟩ := (hist_mem _ _ _).mp ha
  exact (hist_mem _ _ _).mpr ⟨j,hj.trans_le (book_mono w.H u h).length_le,he⟩

theorem hist_active {j m : Subject p} (ha : assignment w.H P u j = some m)
    {c : Counter} {a : Challenge p} (h : accepted w.K u j = some (c,a)) :
    a ∈ w.hist P u :=
  (hist_mem _ _ _).mpr ⟨j,(List.getElem?_eq_some_iff.mp ha).choose,Search.fill_some h _⟩

def visible (v : Pos) := Pos.Visible p (w.hist P u) (codes (encoding w.K u)) v

theorem visible_mono {P P' : Past p n} (h : P <+: P') {v : Pos}
    (hv : w.visible P u v) : w.visible P' u v :=
  Pos.Visible.mono hv (w.hist_mono u h)

theorem visible_active (msg : Tx p) {c : Counter} {a : Challenge p}
    (h : accepted w.K u (slot w.H P u msg) = some (c,a)) :
    a ∈ w.hist (P ++ [.inr (u,msg)]) u :=
  w.hist_active _ _ (assignment_slot w.H P u msg) h

variable (hr : r ≤ 2^(8*p.msgBytes))

def plan : Plan p n r := fun i j => w.pad i (Fin.castLE hr j)

theorem hist_plan (hq : requests P u ≤ r) :
    w.hist P u ⊆ List.ofFn (w.plan hr u) := by
  intro a ha
  obtain ⟨j,hj,he⟩ := (hist_mem _ _ _).mp ha
  have h := hj.trans_le ((book_bound w.H P u).trans hq)
  exact List.mem_ofFn.mpr ⟨⟨j.val,h⟩,he⟩

def tapes : Tapes p n r := fun i j =>
  ((fun c => (trial p).get (w.K (i,.route (Fin.castLE hr j) c))), w.dummy i (Fin.castLE hr j))

end World

namespace Tapes

variable (w : World p n) (z : Tapes p n r)

def replace (i : Fin n) (j : Subject p) :=
  if hj : j.val < r then (z i ⟨j.val,hj⟩).2 else w.dummy i j

def replaceK (key : Key p n) : Answer :=
  match key.2 with
  | .route j c => if hj : j.val < r then
      (trial p).set (w.K key) ((z key.1 ⟨j.val,hj⟩).1 c)
    else w.K key
  | _ => w.K key

def set : World p n :=
  ((w.seeds,replace w z),replaceK w z,w.H)

variable (hr : r ≤ 2^(8*p.msgBytes))

theorem read : (set w z).tapes hr = z := by
  funext u j
  apply Prod.ext
  · funext c
    simp only [World.tapes,World.K,set,replaceK,Fin.val_castLE,dite_eq_left j.isLt,
      Cell.read,Fin.eta]
  · simp only [World.tapes,World.dummy,set,replace,Fin.val_castLE,dite_eq_left j.isLt,Fin.eta]

theorem same : set w (w.tapes hr) = w := by
  have hd : replace w (w.tapes hr) = w.dummy := by
    funext u j
    unfold replace
    split
    · rfl
    · rfl
  have hk : replaceK w (w.tapes hr) = w.K := by
    funext k
    obtain ⟨u,k⟩ := k
    cases k with
    | route j c =>
      simp only [replaceK]
      split
      · exact Cell.same _ _
      · rfl
    | _ => rfl
  rw [set,hd,hk]

theorem twice (z' : Tapes p n r) : set (set w z) z' = set w z' := by
  have hd : replace (set w z) z' = replace w z' := by
    funext u j
    by_cases hx : j.val < r <;> simp [replace,set,World.dummy,hx]
  have hk : replaceK (set w z) z' = replaceK w z' := by
    funext k
    obtain ⟨u,k⟩ := k
    cases k with
    | route j c =>
      by_cases hx : j.val < r <;> simp [replaceK,set,World.K,hx]
    | _ => rfl
  unfold set at *
  rw [hd,hk]

def cell : Cell (World p n) (Tapes p n r) where
  get x := x.tapes hr
  set := set
  read x t := read x t hr
  same x := same x hr
  twice x t v := twice x t v

end Tapes

namespace World

variable (hr : r ≤ 2^(8*p.msgBytes))

theorem plan_eq [Nonempty (Challenge p)] (w : World p n) :
    w.plan hr = (planned p n r).get ((Tapes.cell hr).get w) := by
  funext u j
  rw [planned, Cell.family_get, Cell.family_get, Search.accepted_pair]
  rfl

set_option synthInstance.maxSize 1024 in
instance fintype : Fintype (World p n) :=
  inferInstanceAs (Fintype (Extra p n × Vault p n × Table p))

instance nonempty [Nonempty (Challenge p)] : Nonempty (World p n) :=
  inferInstanceAs (Nonempty (Extra p n × Vault p n × Table p))

theorem mean_plan [Nonempty (Challenge p)] :
    average (fun w : World p n => largest (w.plan hr)) = maxCover p n r := by
  simp_rw [plan_eq]
  exact mean_largest p (Tapes.cell hr)

end World
end Graft
end
end
