module
public import Graft.Game
public import Graft.Prehash

@[expose] public section

/-!
# Reduction to explicit bad events in the comparison experiment

For each deterministic adaptive strategy, any comparison run outside
the enumerated bad events gives a true run with the same transcript.
An accepting claim satisfying the quota is an exact replay, including
all counters and all supplied labels. The entropy-preserving comparison
then bounds the true success probability by the bad-event probability.
-/

noncomputable section
namespace Graft
open Pos Vault Game leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

variable {p : Profile} [Layout p] {n r : ℕ}

namespace World

variable (w : World p n) (P : Past p n) (hr : r ≤ 2^(8*p.msgBytes))

structure Good : Prop where
  distinct : Distinct w.seeds w.K
  unguessed : w.Unguessed P
  unhit : w.Unhit P hr
  pre : NoClash w.H P

variable [Nonempty (WotsWord p)]

theorem keys_eq (hd : Distinct w.seeds w.K) (u : Fin n) :
    keys w.seeds (w.swapped P) u = (pk w.K u, w.seeds u, pk w.K u) :=
  Assign.keygen u (Assign.separated hd (assignment_unique _ _)) w.H

theorem swapped_subject (hd : Distinct w.seeds w.K) (m : Tx p) :
    eval (w.swapped P) (subject m) = eval w.H (subject m) :=
  Assign.subject (Assign.separated hd (assignment_unique _ _)) w.H m

theorem swap_response (hd : Distinct w.seeds w.K) (hg : w.Unguessed P) :
    Across P (fun Q x => real w.seeds (w.swapped P) Q x = shadow w Q x) := by
  intro Q x hx
  cases x with
  | inl q => exact (w.reply_eq Q (prefix_before hx) hd (hg Q q hx)).symm
  | inr req =>
    obtain ⟨u,m⟩ := req
    rw [real,shadow,w.keys_eq P hd]
    exact Assign.sign u (Assign.separated hd (assignment_unique _ _)) w.H
      (assignment_later w.H Q u m hx)

theorem no_forgery (ok : w.Good P hr) (u : Fin n) (m : Tx p) (σ : Signature p)
    (hq : requests P u ≤ r)
    (ha : eval (w.swapped P) (verify (pk w.K u) m σ) = true)
    (ht : traceH (w.swapped P) (verify (pk w.K u) m σ) ⊆ calls P) :
    Sum.inr (u,m) ∈ P ∧ eval (w.swapped P) (sign (w.seeds u,pk w.K u) m) = some σ := by
  have hf := w.forced P u hr ok.distinct ok.unguessed ok.unhit
  have hv := w.vector_bound P u hr ok.distinct ok.unguessed ok.unhit
  have hb := w.trial_bound P u hr ok.distinct ok.unguessed ok.unhit hq m
  have hb' : TrialBound (pk w.K u) (eval (w.swapped P) (subject m))
      (saltFor w.K u (eval w.H (subject m))) (w.received P u m) (w.hist P u)
      (w.swapped P) (calls P) := by
    rw [swapped_subject w P ok.distinct]; exact hb
  have he := authenticate (tag w.K u) (labels w.K u) (encoding w.K u)
    (saltFor w.K u (eval w.H (subject m))) (w.received P u m) (w.hist P u)
    (w.swapped P) m σ (calls P) hf hv hb' ht ha
  have hm : eval w.H (subject m) ∈ (book w.H P u).val := by
    by_contra h
    simp [received,h,emitted] at he
  obtain ⟨old,ho,heq⟩ := (book_mem w.H P u _).mp hm
  have htr : traceH w.H (subject m) ⊆ calls P := by
    rw [subject_trace_eq w.H (w.swapped P)]
    rw [verify,traceH_bind] at ht
    exact fun _ hx => ht (List.mem_append_left _ hx)
  have hold := subject_unique w.H P ok.pre m old u htr ho heq.symm
  subst old
  have hs : assignment w.H P u (slot w.H P u m) = some (eval w.H (subject m)) := by
    have h := Book.slot_spec (book w.H P u) (eval w.H (subject m))
    rw [Book.add,dite_eq_left hm] at h
    exact h
  rw [received,ite_eq_left hm] at he
  refine ⟨ho,?_⟩
  exact (Assign.sign u (Assign.separated ok.distinct (assignment_unique _ _)) w.H hs).trans he

end World

namespace Game

variable (a : Strategy p n) (hr : r ≤ 2^(8*p.msgBytes))

def report (w : World p n) := assignment w.H (trace a w)

def readReport (seeds : Seeds n) (H : Table p) := assignment H (run a seeds H).2

def bad (w : World p n) := ¬w.Good (trace a w) hr

variable [Nonempty (WotsWord p)]

theorem replay (w : World p n) (h : ¬bad a hr w) :
    run a w.seeds (w.swapped (trace a w)) = compareRun a w := by
  have ok : w.Good (trace a w) hr := not_not.mp h
  have hpk : (fun u => (keys w.seeds (w.swapped (trace a w)) u).1) = pk w.K := by
    funext u
    rw [w.keys_eq _ ok.distinct]
  rw [run,hpk]
  exact Play.replay _ (w.swap_response (trace a w) ok.distinct ok.unguessed)

theorem swapped_loses (w : World p n) (h : ¬bad a hr w) :
    report a w = readReport a w.seeds (w.swapped (trace a w)) ∧
      ¬wins a r w.seeds (w.swapped (trace a w)) := by
  have ok : w.Good (trace a w) hr := not_not.mp h
  have he := replay a hr w h
  constructor
  · rw [readReport,he]
    exact (assignment_congr _ (w.swapped_subject _ ok.distinct)).symm
  · have hv := run_verified a w.seeds (w.swapped (trace a w))
    rw [he] at hv
    rw [wins,he]
    let f := (compareRun a w).1.1
    intro hwin
    obtain ⟨ha,hq,hn⟩ := hwin
    have hkey := w.keys_eq (trace a w) ok.distinct f.1
    change eval _ (verify (keys w.seeds (w.swapped (trace a w)) f.1).1 f.2.1 f.2.2) =
        (compareRun a w).1.2 ∧
        traceH _ (verify (keys w.seeds (w.swapped (trace a w)) f.1).1 f.2.1 f.2.2) ⊆ _ at hv
    rw [hkey] at hv
    obtain ⟨hm,hs⟩ := w.no_forgery _ _ ok f.1 f.2.1 f.2.2 hq (hv.1.trans ha) hv.2
    apply hn hm
    rw [w.keys_eq _ ok.distinct]
    exact hs

set_option synthInstance.maxSize 1024 in
theorem reduce [Nonempty (Challenge p)] :
    average (fun S : Seeds n => average (fun H : Table p => mark (wins a r S H))) ≤
      average (fun w : World p n => mark (bad a hr w)) := by
  have key := Program.compare (E := Extra p n) (K := Key p n) (D := Input p)
    (R := Expansion.Answer) (T := Assignment p n)
    (fun e A => Assign.program e.1 A) (report a)
    (fun e H => readReport a e.1 H) (fun e H => wins a r e.1 H) (bad a hr)
    (fun w hw => Assign.separated (not_not.mp hw).distinct (assignment_unique _ _))
    (fun w hw => swapped_loses a hr w hw)
  rw [average_prod] at key
  simpa only [average_const] using key

end Game
end Graft
end
end
