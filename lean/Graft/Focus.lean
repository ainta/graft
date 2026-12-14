module
public import Graft.Hidden

@[expose] public section

/-!
# Selecting a public operation by number

Arbitrarily many signing requests can precede a public query. Only
public operations advance this index. The selected operation and its
prefix are stable under the four resamplings when they are eligible.
-/

noncomputable section
namespace Graft
open Game
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ}

structure Turn (p : Profile) [Layout p] (n : ℕ) where
  past : Past p n
  query : Input p

namespace Turn

variable (s : Turn p n)

def initial : Turn p n := ⟨[],.derive 0⟩
def index := s.past.countP Move.direct
def history := s.past ++ [.inl s.query]
def fresh := s.query ∉ calls s.past

theorem occurs_lt {P : Past p n} (h : s.history <+: P) :
    s.index < P.countP Move.direct := by
  apply lt_of_lt_of_le _ h.countP_le
  rw [history,List.countP_append]
  simp [index,List.countP_cons,Move.direct,Sum.isLeft]

theorem before_lt {Q : Past p n} (h : s.history <+: Q) :
    s.index < Q.countP Move.direct := s.occurs_lt h

theorem unique {P : Past p n} {t : Turn p n} (hs : s.history <+: P) (ht : t.history <+: P)
    (he : s.index = t.index) : s = t := by
  have hl : s.past.length = t.past.length := by
    rcases lt_trichotomy s.past.length t.past.length with h|h|h
    · have hp := prefix_length hs (prefix_before ht) (by simpa [history] using h)
      exact False.elim ((Nat.ne_of_lt (s.before_lt hp)) he)
    · exact h
    · have hp := prefix_length ht (prefix_before hs) (by simpa [history] using h)
      exact False.elim ((Nat.ne_of_lt (t.before_lt hp)) he.symm)
  have eq := prefix_unique hs ht (by simp [history,hl])
  obtain ⟨P,q⟩ := s
  obtain ⟨Q,r⟩ := t
  simp only [history] at eq
  obtain ⟨h₁,h₂⟩ := List.append_inj eq hl
  obtain rfl := (show P = Q from h₁)
  obtain rfl := Sum.inl.inj (List.cons.inj h₂).1
  rfl

end Turn

theorem first_prefix {α : Type} {x : α} {P : List α} (h : x ∈ P) :
    ∃ Q, Q ++ [x] <+: P ∧ x ∉ Q := by
  induction P using List.reverseRecOn with
  | nil => contradiction
  | append_singleton Q y ih =>
    by_cases hx : x ∈ Q
    · obtain ⟨R,hr,hn⟩ := ih hx
      exact ⟨R,hr.trans (List.prefix_append _ _),hn⟩
    · obtain rfl := List.mem_singleton.mp ((List.mem_append.mp h).resolve_left hx)
      exact ⟨Q,List.prefix_rfl,hx⟩

namespace Focus

variable (a : Strategy p n) (i : ℕ) (w : World p n)

def live := ∃ s : Turn p n, s.history <+: trace a w ∧ s.index = i

def step : Turn p n := if h : live a i w then h.choose else Turn.initial

theorem chosen (s : Turn p n) (hs : s.history <+: trace a w) (he : s.index = i) :
    live a i w ∧ step a i w = s := by
  have hl : live a i w := ⟨s,hs,he⟩
  refine ⟨hl,?_⟩
  rw [step,dite_eq_left hl]
  exact Turn.unique _ hl.choose_spec.1 hs (hl.choose_spec.2.trans he.symm)

theorem live_spec (hl : live a i w) :
    (step a i w).history <+: trace a w ∧ (step a i w).index = i := by
  rw [step,dite_eq_left hl]
  exact hl.choose_spec

theorem stable (hl : live a i w) {w' : World p n}
    (h : Related w w' (step a i w).past) :
    live a i w' ∧ step a i w' = step a i w := by
  obtain ⟨hs,he⟩ := live_spec a i w hl
  exact chosen a i w' (step a i w) (h.next a hs) he

theorem charged {q s : ℕ} (h : Funds a q s) (t : Turn p n)
    (ht : t.history <+: trace a w) :
    ∃ j : Fin (q+p.verifyCalls), live a j.val w ∧ step a j.val w = t := by
  have he := (t.occurs_lt ht).trans_le (counts a h w).1
  exact ⟨⟨t.index,he⟩,chosen a t.index w t ht rfl⟩

theorem first {q s : ℕ} (h : Funds a q s) {x : Input p} (hx : x ∈ calls (trace a w)) :
    ∃ j : Fin (q+p.verifyCalls), live a j.val w ∧ (step a j.val w).fresh ∧
      (step a j.val w).query = x := by
  obtain ⟨R,hR,hn⟩ := first_prefix (call_mem.mp hx)
  obtain ⟨j,hj,he⟩ := charged a w h ⟨R,x⟩ hR
  exact ⟨j,hj,by rw [he]; exact fun h => hn (call_mem.mp h),by rw [he]⟩

end Focus
end Graft
end
end
