module
public import Graft.LocalShell

@[expose] public section

/-!
# Enumerating the finite grid

When the next cutoff is at its cap, multiply the prefix polynomial for
the cutoffs already visited by the full polynomial of the suffix to
count the words allowed at this split. The other products keep track
of the two boundary weights and the number of exact-slot words.
-/

namespace Graft.Local

structure GridRow where
  exactWords : ℕ
  splits : List ℕ
  first : ℕ
  second : ℕ
  sign : ℤ

structure State where
  pre : ℕ := 1
  splitsRev : List ℕ := []
  first : ℕ := 1
  second : ℕ := 1
  sign : ℤ := 1

def advance (e c m suffix : ℕ) (s : State) : State where
  pre := s.pre * P m
  splitsRev := (if m = c then digit (s.pre * suffix) e else 0) :: s.splitsRev
  first := s.first * polyOne c m
  second := s.second * polyTwo c m
  sign := s.sign * (if m = c then 1 else -1)

def finish (e : ℕ) (s : State) : GridRow where
  exactWords := digit s.pre e
  splits := s.splitsRev.reverse
  first := digit s.first e
  second := digit s.second (e+32*e)
  sign := s.sign

def enumerate (e : ℕ) (s : State) : List ℕ → List GridRow
  | [] => [finish e s]
  | c::cs =>
    let suffix := ((c::cs).map P).prod
    (List.ofFn fun m : Fin (c+1) =>
      enumerate e (advance e c m.val suffix s) cs).flatten

def grid (p : Profile) := enumerate p.e {} (List.ofFn p.cap)

variable {t : ℕ}

def tailSplits (e pre : ℕ) (cap m : Fin t → ℕ) :=
  List.ofFn fun i =>
    if m i = cap i then
      digit (pre * ∏ j, P (if j.val < i.val then m j else cap j)) e
    else 0

def describe (e : ℕ) (s : State) (cap m : Fin t → ℕ) : GridRow where
  exactWords := digit (s.pre * ∏ i, P (m i)) e
  splits := s.splitsRev.reverse ++ tailSplits e s.pre cap m
  first := digit (s.first * ∏ i, polyOne (cap i) (m i)) e
  second := digit (s.second * ∏ i, polyTwo (cap i) (m i)) (e+32*e)
  sign := s.sign * ∏ i, if m i = cap i then 1 else -1

theorem tailSplits_succ (e pre : ℕ) (cap m : Fin (t+1) → ℕ) :
    tailSplits e pre cap m =
      (if m 0 = cap 0 then digit (pre * ∏ j, P (cap j)) e else 0) ::
        tailSplits e (pre * P (m 0)) (fun i : Fin t => cap i.succ) (fun i => m i.succ) := by
  unfold tailSplits
  rw [List.ofFn_succ]
  simp only [Fin.val_zero,Fin.val_succ,Nat.not_lt_zero,ite_false]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,Nat.zero_lt_succ,Nat.succ_lt_succ_iff,ite_true,
    mul_assoc]

theorem describe_succ (e : ℕ) (s : State) (cap m : Fin (t+1) → ℕ) :
    describe e s cap m =
      describe e (advance e (cap 0) (m 0) (∏ i, P (cap i)) s)
        (fun i : Fin t => cap i.succ) (fun i => m i.succ) := by
  simp only [describe,advance,Fin.prod_univ_succ,tailSplits_succ,mul_assoc,
    List.reverse_cons,List.append_assoc,List.singleton_append]

abbrev Digits (cap : Fin t → ℕ) := (i : Fin t) → Fin (cap i+1)

theorem map_prod (f : ℕ → ℕ) (a : Fin t → ℕ) :
    (List.map f (List.ofFn a)).prod = ∏ i, f (a i) := by
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply]

theorem enumerate_correct (e : ℕ) (s : State) (cap : Fin t → ℕ) (f : GridRow → ℕ) :
    ((enumerate e s (List.ofFn cap)).map f).sum =
      ∑ m : Digits cap, f (describe e s cap fun i => (m i).val) := by
  induction t generalizing s with
  | zero =>
    simp [describe,tailSplits,finish,enumerate]
  | succ t ih =>
    let D (i : Fin (t+1)) := Fin (cap i+1)
    rw [← (Fin.consEquiv D).sum_comp,Fintype.sum_prod_type,List.ofFn_succ,enumerate]
    simp only [List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,
      Function.comp_apply,ih,Fin.consEquiv_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [describe_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,List.map_cons,List.prod_cons,Fin.prod_univ_succ]
    exact congrArg (fun r => f (describe e (advance e (cap 0) x.val (P (cap 0) * r) s)
      (fun i : Fin t => cap i.succ) (fun i => (y i).val)))
      (map_prod P (fun i : Fin t => cap i.succ))

end Graft.Local
end
