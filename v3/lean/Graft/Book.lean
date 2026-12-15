module
public import Graft.Separate

@[expose] public section

/-!
# Transcript of distinct subjects

A query trace records all typed public hash calls and all signing
requests. The book of a user appends a subject only on its first
request. Failures still occupy their slots. The adversary is never
restricted from repeating a request.
-/

noncomputable section
namespace Graft
open scoped Classical

abbrev Request (p : Profile) (n : ℕ) := Fin n × Tx p
abbrev Move (p : Profile) [Layout p] (n : ℕ) := Input p ⊕ Request p n
abbrev Past (p : Profile) [Layout p] (n : ℕ) := List (Move p n)
abbrev Book (p : Profile) := {xs : List (Subject p) // xs.Nodup}

variable {p : Profile} {n : ℕ}

namespace Book

variable (b : Book p) (m : Subject p)

def add : Book p :=
  if h : m ∈ b.val then b else
    ⟨b.val ++ [m],by rw [List.nodup_append_comm]; simp [h,b.property]⟩

@[simp] theorem mem_add (x : Subject p) :
    x ∈ (add b m).val ↔ x ∈ b.val ∨ x = m := by
  unfold add
  split
  · rename_i h
    exact ⟨Or.inl,fun hx => hx.elim id (fun h' => h'.symm ▸ h)⟩
  · simp

theorem added : m ∈ (add b m).val := (mem_add _ _ _).mpr (Or.inr rfl)
theorem prefix_add : b.val <+: (add b m).val := by
  unfold add
  split
  · exact List.prefix_rfl
  · exact List.prefix_append _ _

theorem add_length : (add b m).val.length ≤ b.val.length + 1 := by
  unfold add
  split <;> simp

theorem bound : b.val.length ≤ 2^(8*p.msgBytes) := by
  simpa only [Subject,Bits,Fintype.card_fin] using b.property.length_le_card

def slot : Subject p :=
  let l := add b m
  ⟨l.val.idxOf m,(List.idxOf_lt_length_of_mem (added b m)).trans_le (bound l)⟩

theorem slot_spec : (add b m).val[(slot b m).val]? = some m := by
  have h := List.idxOf_lt_length_of_mem (added b m)
  exact (List.getElem?_eq_getElem h).trans (congrArg some (List.getElem_idxOf h))

theorem unique {j k : Subject p}
    (hj : b.val[j.val]? = some m) (hk : b.val[k.val]? = some m) : j = k := by
  have h := (List.getElem?_eq_some_iff.mp hj).choose
  exact Fin.ext ((List.Nodup.getElem?_inj h b.property).mp (hj.trans hk.symm))

theorem lookup_mono {b' : Book p} {j : Subject p}
    (hb : b.val <+: b'.val) (h : b.val[j.val]? = some m) :
    b'.val[j.val]? = some m := by
  obtain ⟨xs,he⟩ := hb
  rw [← he,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
  exact h

end Book

variable [Layout p]

namespace Move

def direct : Move p n → Bool := Sum.isLeft
def sign : Move p n → Bool := Sum.isRight
def forUser (u : Fin n) : Move p n → Bool
  | .inl _ => false
  | .inr (v,_) => decide (u = v)

def preimage : Move p n → Option Message
  | .inl (.pre m) => some m
  | .inr (_, .raw _ m) => some m
  | _ => none

def add (H : Table p) (u : Fin n) (b : Book p) : Move p n → Book p
  | .inl _ => b
  | .inr (v,msg) => if u = v then Book.add b (eval H (subject msg)) else b

end Move

variable (H : Table p) (P : Past p n) (u : Fin n)

def book : Book p := P.foldl (Move.add H u) ⟨[],List.nodup_nil⟩

def assignment : Assignment p n := fun v j => (book H P v).val[j.val]?

def slot (msg : Tx p) := Book.slot (book H P u) (eval H (subject msg))

def requests := P.countP (Move.forUser u)

@[simp] theorem book_nil : (book H [] u).val = [] := rfl

theorem book_append (x : Move p n) : book H (P ++ [x]) u = Move.add H u (book H P u) x := by
  rw [book,List.foldl_append]; rfl

theorem book_mono {P P' : Past p n} (h : P <+: P') :
    (book H P u).val <+: (book H P' u).val := by
  obtain ⟨xs,rfl⟩ := h
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [← List.append_assoc,book_append]
    apply ih.trans
    cases x with
    | inl => exact List.prefix_rfl
    | inr r =>
      obtain ⟨v,msg⟩ := r
      rw [Move.add]
      split
      · exact Book.prefix_add _ _
      · exact List.prefix_rfl

theorem book_bound : (book H P u).val.length ≤ requests P u := by
  unfold requests
  induction P using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [book_append,List.countP_append]
    cases x with
    | inl => simpa [Move.add,Move.forUser] using ih
    | inr r =>
      obtain ⟨v,msg⟩ := r
      by_cases he : u = v
      · simpa [Move.add,Move.forUser,he] using
          (Book.add_length (book H xs u) (eval H (subject msg))).trans (Nat.add_le_add_right ih 1)
      · simpa [Move.add,Move.forUser,he] using ih

theorem book_mem (m : Subject p) :
    m ∈ (book H P u).val ↔ ∃ msg, Sum.inr (u,msg) ∈ P ∧ eval H (subject msg) = m := by
  induction P using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [book_append]
    cases x with
    | inl => simpa [Move.add] using ih
    | inr r =>
      obtain ⟨v,msg⟩ := r
      by_cases he : u = v
      · subst v
        simp only [Move.add,ite_true,Book.mem_add,ih,List.mem_append,List.mem_singleton,
          Sum.inr.injEq,Prod.mk.injEq,true_and]
        constructor
        · rintro (⟨m',hm',he'⟩|he')
          · exact ⟨m',Or.inl hm',he'⟩
          · exact ⟨msg,Or.inr rfl,he'.symm⟩
        · rintro ⟨m',hm',he'⟩
          rcases hm' with hm'|rfl
          · exact Or.inl ⟨_,hm',he'⟩
          · exact Or.inr he'.symm
      · simpa [Move.add,he] using ih

theorem assignment_unique : (assignment H P).Unique :=
  fun v _ _ m => Book.unique (book H P v) m

theorem assignment_mono {P P' : Past p n} (h : P <+: P') {j m : Subject p}
    (ha : assignment H P u j = some m) : assignment H P' u j = some m :=
  Book.lookup_mono _ _ (book_mono H u h) ha

theorem assignment_mem {j m : Subject p} (ha : assignment H P u j = some m) :
    m ∈ (book H P u).val := by
  obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp ha
  exact he ▸ List.getElem_mem hj

theorem assignment_slot (msg : Tx p) :
    assignment H (P ++ [.inr (u,msg)]) u (slot H P u msg) = some (eval H (subject msg)) := by
  rw [assignment,book_append,Move.add,ite_eq_left rfl]
  exact Book.slot_spec _ _

theorem assignment_later {P' : Past p n} (msg : Tx p)
    (h : P ++ [.inr (u,msg)] <+: P') :
    assignment H P' u (slot H P u msg) = some (eval H (subject msg)) :=
  assignment_mono H u h (assignment_slot H P u msg)

end Graft
end
end
