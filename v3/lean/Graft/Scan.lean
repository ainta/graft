module
public import Graft.Algo

@[expose] public section

/-!
# Explicit bounded search in the signing algorithm

A rejected counter is followed by its successor. Exhausting all
counters returns failure and a successful counter ends the search.
-/

noncomputable section
namespace Graft
open scoped Classical

namespace Search

variable {p : Profile} [Layout p] {A : Type} {J : ℕ}
variable (f : Fin J → Algo p (Option A))

def scan : List (Fin J) → Algo p (Option (Fin J × A))
  | [] => pure none
  | c::xs => f c >>= fun y => match y with
      | some a => pure (some (c,a))
      | none => scan xs

theorem scan_bound (h : ∀ c, Bounded (f c) 1) (xs : List (Fin J)) :
    Bounded (scan f xs) xs.length := by
  induction xs with
  | nil => exact bounded_pure _ _
  | cons c xs ih =>
    rw [scan,List.length_cons,Nat.add_comm]
    apply (h c).bind
    rintro (_|y)
    · exact ih
    · exact bounded_pure _ _

variable (H : Table p)

theorem scan_none (xs : List (Fin J)) (h : eval H (scan f xs) = none) :
    ∀ c ∈ xs, eval H (f c) = none := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    rw [scan,eval_bind] at h
    cases he : eval H (f c) with
    | none =>
      rw [he] at h
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact he
      · exact ih h j hj
    | some a => simp [he] at h

theorem scan_some {c : Fin J} {a : A} (xs : List (Fin J)) (hs : xs.Pairwise (· < ·))
    (h : eval H (scan f xs) = some (c,a)) :
    c ∈ xs ∧ eval H (f c) = some a ∧ ∀ j ∈ xs, j < c → eval H (f j) = none := by
  induction xs with
  | nil => simp [scan] at h
  | cons i xs ih =>
    rw [scan,eval_bind] at h
    obtain ⟨hi,hs⟩ := List.pairwise_cons.mp hs
    cases he : eval H (f i) with
    | none =>
      rw [he] at h
      obtain ⟨hc,ha,hb⟩ := ih hs h
      refine ⟨List.mem_cons_of_mem _ hc,ha,?_⟩
      intro j hj hj'
      rcases List.mem_cons.mp hj with rfl|hj
      · exact he
      · exact hb j hj hj'
    | some b =>
      simp only [he,eval_pure,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨List.mem_cons_self,he,?_⟩
      intro j hj hj'
      rcases List.mem_cons.mp hj with rfl|hj
      · exact False.elim (lt_irrefl _ hj')
      · exact False.elim ((not_lt_of_ge (hi j hj).le) hj')

def run : Algo p (Option (Fin J × A)) := scan f (List.finRange J)

theorem run_bound (h : ∀ c, Bounded (f c) 1) : Bounded (run f) J := by
  simpa only [run,List.length_finRange] using scan_bound f h (List.finRange J)

theorem run_eval : eval H (run f) = first (fun i => eval H (f i)) := by
  unfold run
  cases he : eval H (scan f (List.finRange J)) with
  | none => exact (first_none.mpr fun i => scan_none f H _ he i (List.mem_finRange _)).symm
  | some z =>
    obtain ⟨c,a⟩ := z
    obtain ⟨_,ha,hb⟩ := scan_some f H _ (List.pairwise_lt_finRange J) he
    exact (first_some.mpr ⟨fun j hj => hb j (List.mem_finRange _) hj,ha⟩).symm

end Search
end Graft
end
end
