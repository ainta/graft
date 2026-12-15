module
public import Graft.Hits

@[expose] public section

/-!
# Adaptive interaction and replay of a prefix

A deterministic oracle program can choose each next operation from the
entire transcript of answers. Its handler is allowed to depend on all
earlier requests. The history stores operations in chronological order.
An agreement up to a query preserves that query, even when its answer
will be different.
-/

noncomputable section
namespace Graft
open OracleComp OracleSpec leanSphincs.Model leanSphincs.Transfer
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ} {X Y : Type}

theorem prefix_length {α : Type} {s t v : List α} (hs : s <+: v) (ht : t <+: v)
    (hlen : s.length ≤ t.length) : s <+: t := by
  rcases List.prefix_or_prefix_of_prefix hs ht with h|h
  · exact h
  · rw [h.eq_of_length (Nat.le_antisymm h.length_le hlen)]

theorem prefix_unique {α : Type} {s t v : List α} (hs : s <+: v) (ht : t <+: v)
    (hlen : s.length = t.length) : s = t :=
  (prefix_length hs ht hlen.le).eq_of_length hlen

abbrev Interface (p : Profile) [Layout p] (n : ℕ) :=
  HashSpec p + (Request p n →ₒ Option (Signature p))
abbrev Script (p : Profile) [Layout p] (n : ℕ) := OracleComp (Interface p n)
abbrev Handler (p : Profile) [Layout p] (n : ℕ) :=
  Past p n → (x : Move p n) → (Interface p n).Range x

def handle (D : Handler p n) : QueryImpl (Interface p n) (StateM (Past p n)) :=
  fun x P => (D P x,P ++ [x])

def play (D : Handler p n) (a : Script p n X) (P : Past p n) : X × Past p n :=
  (simulateQ (handle D) a).run P

namespace Play

variable (D : Handler p n) (P : Past p n)

@[simp] theorem pure_run (y : X) : play D (pure y : Script p n X) P = (y,P) := by
  simp only [play,simulateQ_pure]
  rfl

theorem query (t : Move p n) (k : (Interface p n).Range t → Script p n X) :
    play D (liftM ((Interface p n).query t) >>= k) P =
      play D (k (D P t)) (P ++ [t]) := by
  simp only [play,simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
  rfl

theorem bind (a : Script p n X) (f : X → Script p n Y) :
    play D (a >>= f) P = play D (f (play D a P).1) (play D a P).2 := by
  simp only [play,simulateQ_bind,StateT.run_bind]
  rfl

theorem map (a : Script p n X) (f : X → Y) :
    play D (f <$> a) P = (f (play D a P).1, (play D a P).2) := by
  rw [map_eq_bind_pure_comp,bind,Function.comp_apply,pure_run]

theorem grows (a : Script p n X) : P <+: (play D a P).2 := by
  induction a using OracleComp.inductionOn generalizing P with
  | pure => simp
  | query_bind t k ih =>
    rw [query]
    exact (List.prefix_append _ _).trans (ih _ _)

variable {D P} {D' : Handler p n}

/-- Reproduce an entire run. -/
theorem replay (a : Script p n X)
    (h : Across (play D a P).2 (fun Q x => D' Q x = D Q x)) :
    play D' a P = play D a P := by
  induction a using OracleComp.inductionOn generalizing P with
  | pure => simp
  | query_bind t k ih =>
    rw [query] at h
    have he := h P t (grows D _ _)
    rw [query,query,he]
    exact ih _ h

/-- Reproduce the prefix including the chosen query, without requiring
agreement on its answer. -/
theorem until_query (a : Script p n X) {Q : Past p n} {x : Move p n}
    (hp : P <+: Q) (hx : Q ++ [x] <+: (play D a P).2)
    (h : Across Q (fun R y => D' R y = D R y)) :
    Q ++ [x] <+: (play D' a P).2 := by
  induction a using OracleComp.inductionOn generalizing P with
  | pure => simpa using hx
  | query_bind t k ih =>
    rw [query] at hx ⊢
    have hg := grows D (P ++ [t]) (k (D P t))
    rcases Nat.eq_or_lt_of_le hp.length_le with he|he
    · have eq := prefix_unique hx hg (by simp [he])
      rw [eq]
      exact grows _ _ _
    · have ht := prefix_length hg (prefix_before hx) (by simp; omega)
      rw [h _ _ ht]
      exact ih _ ht hx

def charge (which : Move p n → Bool) (x : Move p n) := if which x then 1 else 0

theorem count (D : Handler p n) (P : Past p n) (a : Script p n X)
    (which : Move p n → Bool) {q : ℕ} (h : QueryCostAtMost a (charge which) q) :
    (play D a P).2.countP which ≤ P.countP which + q := by
  induction a using OracleComp.inductionOn generalizing P q with
  | pure => simp
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [query]
    apply (ih _ (P ++ [t]) (h.2 _)).trans
    rw [List.countP_append]
    by_cases ht : which t <;> simp [charge,ht] at h ⊢; omega

end Play

abbrev Claim (p : Profile) (n : ℕ) := Fin n × Tx p × Signature p
abbrev Public (p : Profile) (n : ℕ) := Fin n → PublicKey p
abbrev Strategy (p : Profile) [Layout p] (n : ℕ) :=
  Public p n → Script p n (Claim p n)

structure Funds (a : Strategy p n) (direct sign : ℕ) : Prop where
  hashes : ∀ keys, QueryCostAtMost (a keys) (Play.charge Move.direct) direct
  signs : ∀ keys, QueryCostAtMost (a keys) (Play.charge Move.sign) sign

end Graft
end
end
