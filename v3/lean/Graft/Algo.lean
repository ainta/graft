module
public import Graft.Input
public import Proof.Transfer.QueryCost

@[expose] public section

/-!
# Algorithms with typed hash queries

A deterministic algorithm sees the fixed-width digest or the requested
prefix of a SHAKE reply. The unused side of the pair is zeroed. A table
is a full random function in the later experiment.
-/

noncomputable section
namespace Graft

open OracleComp OracleSpec Expansion leanSphincs.Model leanSphincs.Transfer
open scoped Classical

def Expansion.cut (n : ℕ) (x : Xof) : Xof :=
  fun i => if i.val < n then x i else 0

theorem Expansion.part_cut {d w n : ℕ} {h : d+w ≤ maxBytes} (hn : d+w ≤ n) (x : Xof) :
    (part h).get (cut n x) = (part h).get x := by
  funext j
  rw [part_get,part_get]
  exact ite_eq_left (show d + j.val < n by omega)

theorem Expansion.block_cut (n : ℕ) (hn : n ≤ maxBytes) (x : Answer) :
    (block n hn).get (0,cut n x.2) = (block n hn).get x := by
  simp only [block, Cell.comp, Cell.second, part_cut (show 0+n ≤ n by omega)]

theorem Expansion.chunk_cut (p : Profile) {j n : ℕ} (h : (j+1)*p.width ≤ maxBytes)
    (hn : (j+1)*p.width ≤ n) (x : Answer) :
    (chunk p j h).get (0,cut n x.2) = (chunk p j h).get x := by
  rw [Nat.succ_mul] at hn
  simp only [chunk,Cell.comp,Cell.second,part_cut hn]

abbrev HashSpec (p : Profile) [Layout p] := Input p →ₒ Answer
abbrev Algo (p : Profile) [Layout p] := OracleComp (HashSpec p)
abbrev Table (p : Profile) [Layout p] := Input p → Answer

variable {p : Profile} [Layout p] {A B : Type}

def Input.view (q : Input p) (x : Answer) : Answer :=
  if q.usesX then (0,cut q.read x.2) else (x.1,0)

def ask (q : Input p) : Algo p Answer := liftM ((HashSpec p).query q)

def impl (H : Table p) : QueryImpl (HashSpec p) Id := fun q => q.view (H q)

def eval (H : Table p) (a : Algo p A) : A := simulateQ (impl H) a

def traceH (H : Table p) (a : Algo p A) : List (Input p) :=
  ((simulateQ (impl H).withLogging a).run).2.map Sigma.fst

@[simp] theorem eval_pure (H : Table p) (a : A) :
    eval H (pure a : Algo p A) = a := by
  simp only [eval, simulateQ_pure]
  rfl

@[simp] theorem eval_ask (H : Table p) (q : Input p) :
    eval H (ask q) = q.view (H q) := by
  simp only [eval,ask,simulateQ_spec_query]
  rfl

theorem eval_bind (H : Table p) (a : Algo p A) (f : A → Algo p B) :
    eval H (a >>= f) = eval H (f (eval H a)) := by
  simp only [eval, simulateQ_bind]
  rfl

theorem eval_map (H : Table p) (a : Algo p A) (f : A → B) :
    eval H (f <$> a) = f (eval H a) := by
  simp only [eval, simulateQ_map]
  rfl

@[simp] theorem traceH_pure (H : Table p) (a : A) :
    traceH H (pure a : Algo p A) = [] := by
  simp only [traceH, simulateQ_pure]
  rfl

@[simp] theorem traceH_ask (H : Table p) (q : Input p) :
    traceH H (ask q) = [q] := by
  simp only [traceH,ask,simulateQ_spec_query,QueryImpl.withLogging_apply]
  rfl

theorem traceH_query_bind (H : Table p) (q : Input p) (f : Answer → Algo p B) :
    traceH H (ask q >>= f) = q :: traceH H (f (q.view (H q))) := by
  simp only [traceH,ask,simulateQ_bind,simulateQ_spec_query,
    QueryImpl.withLogging_apply,WriterT.run_bind',bind_pure_comp]
  rfl

theorem traceH_bind (H : Table p) (a : Algo p A) (f : A → Algo p B) :
    traceH H (a >>= f) = traceH H a ++ traceH H (f (eval H a)) := by
  induction a using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    change traceH H ((ask q >>= k) >>= f) =
      traceH H (ask q >>= k) ++ traceH H (f (eval H (ask q >>= k)))
    rw [bind_assoc,traceH_query_bind,traceH_query_bind,ih,eval_bind,eval_ask]
    rfl

theorem traceH_map (H : Table p) (a : Algo p A) (f : A → B) :
    traceH H (f <$> a) = traceH H a := by
  rw [map_eq_bind_pure_comp, traceH_bind]
  simp

theorem traceH_congr (a : Algo p A) {H H' : Table p}
    (h : ∀ q ∈ traceH H a, H' q = H q) :
    eval H' a = eval H a ∧ traceH H' a = traceH H a := by
  induction a using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    change ∀ t ∈ traceH H (ask q >>= k), H' t = H t at h
    rw [traceH_query_bind] at h
    have he := h q List.mem_cons_self
    obtain ⟨hv,ht⟩ := ih (q.view (H q)) fun t ht => h t (List.mem_cons_of_mem _ ht)
    change eval H' (ask q >>= k) = eval H (ask q >>= k) ∧
      traceH H' (ask q >>= k) = traceH H (ask q >>= k)
    rw [eval_bind,eval_bind,eval_ask,eval_ask,traceH_query_bind,traceH_query_bind,he]
    exact ⟨hv,congrArg _ ht⟩

abbrev Bounded (a : Algo p A) (n : ℕ) := QueryCostAtMost a (fun _ => 1) n

theorem bounded_ask (q : Input p) : Bounded (ask q) 1 :=
  isWeightBound_query (fun _ => 1) q

theorem bounded_pure (x : A) (n : ℕ := 0) : Bounded (pure x : Algo p A) n :=
  isWeightBound_pure _ _ _

theorem Bounded.trace {a : Algo p A} {n : ℕ} (hb : Bounded a n) (H : Table p) :
    (traceH H a).length ≤ n := by
  induction a using OracleComp.inductionOn generalizing n with
  | pure => simp
  | query_bind q k ih =>
    rw [Bounded,isWeightBound_query_bind_iff] at hb
    change (traceH H (ask q >>= k)).length ≤ n
    rw [traceH_query_bind,List.length_cons]
    exact (Nat.add_le_of_le_sub hb.1 (ih _ (hb.2 _)))

namespace Expansion

abbrev digest (p : Profile) [Layout p] := node p Layout.bitsMax

@[simp] theorem hash_view (t : DomainTag) (b : Block p) (x : Answer) :
    (digest p).get ((Input.hash t b).view x) = (digest p).get x := rfl

@[simp] theorem derive_view (s : Seed) (x : Answer) :
    domain.get ((Input.derive (p := p) s).view x) = domain.get x := rfl

@[simp] theorem encode_view (t : DomainTag) (i : LeafIndex p) (y : Label p)
    (c : Counter) (x : Answer) : ((Input.encode t i y c).view x).1 = x.1 := rfl

@[simp] theorem salt_view (t : DomainTag) (s : Seed) (m : Subject p) (x : Answer) :
    salt.get ((Input.salt (p := p) t s m).view x) = salt.get x :=
  block_cut 24 _ x

set_option exponentiation.threshold 512 in
@[simp] theorem pre_view (m : Message) (x : Answer) :
    pre.get ((Input.pre (p := p) m).view x) = pre.get x :=
  block_cut 48 _ x

set_option exponentiation.threshold 512 in
def trial (p : Profile) : Cell Answer (Trial p) :=
  if h : p.eth then
    Cell.first.comp (Cell.through (finCongr (show 2^256 = 2^p.sampleBits by
      rw [Profile.sampleBits,ite_eq_left h])))
  else
    pre.comp (Cell.through (finCongr (show 2^384 = 2^p.sampleBits by
      rw [Profile.sampleBits,ite_eq_right h])))

set_option exponentiation.threshold 512 in
@[simp] theorem trial_view (pk : PublicKey p) (m : Subject p) (s : Salt) (c : Counter) (x : Answer) :
    (trial p).get ((Input.trial pk m s c).view x) = (trial p).get x := by
  by_cases he : p.eth
  · simp only [trial,dite_eq_left he,Input.view,Input.usesX,decide_eq_true he,
      Bool.not_true,Bool.false_eq_true,ite_false,Cell.comp,Cell.first]
  · have hpre : pre.get (0,cut 48 x.2) = pre.get x := block_cut 48 _ x
    simp only [trial,dite_eq_right he,Input.view,Input.usesX,decide_eq_false he,
      Bool.not_false,ite_true,Input.read,ite_eq_right he,Cell.comp,hpre]

end Expansion
end Graft
end
end
