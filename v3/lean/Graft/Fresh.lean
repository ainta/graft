module
public import Graft.Guesses

@[expose] public section

/-!
# Fresh outputs at public operations

Charge only the first occurrence of each typed public input. For the
message role there is at most one chosen key. The probability price
retains the largest covered fraction of the complete planned histories
as a random variable until the final averaging step.
-/

noncomputable section
namespace Graft
open Vault Pos Expansion leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

variable {p : Profile} [Layout p] {n r : ℕ}

namespace World

variable (w : World p n) (u : Fin n) (q : Input p)

theorem output_price :
    average (fun z : Answer => mark (((baseCell q).set w z).outputHit u q)) ≤ unitRate p.bits := by
  cases q with
  | hash t b =>
    have h := (digest p).uniform (fun y => mark (y = labels w.K u b.1.val))
    rw [avg_point] at h
    apply le_trans _ h.le
    apply average_mono
    intro z
    apply mark_mono
    rintro ⟨_,he⟩
    rw [base_read] at he
    exact he
  | _ => exact average_le_of_le (fun _ => by simp [outputHit])

theorem vector_price :
    average (fun z : Answer => mark (((baseCell q).set w z).vectorHit u q)) ≤ eta p := by
  cases q with
  | encode t i x c =>
    cases h : (encoding w.K u i).map Prod.snd with
    | none =>
      apply average_le_of_le
      intro z
      simp [vectorHit,h]
    | some y =>
      have he := (Cell.first : Cell Answer (Bits 256)).uniform
        (fun z => mark (decodeW p z = some y))
      rw [rate_wots] at he
      apply le_trans _ he.le
      apply average_mono
      intro z
      apply mark_mono
      rintro ⟨_,v,hv,hw⟩
      rw [base_private,h] at hv
      obtain rfl := Option.some.inj hv
      rw [wotsAtHash,base_read] at hw
      exact hw
  | _ => exact average_le_of_le (fun _ => by simp [vectorHit])

theorem plan_base (hr : r ≤ 2^(8*p.msgBytes)) (z : Answer) :
    ((baseCell q).set w z).plan hr = w.plan hr := rfl

theorem route_price [Nonempty (Challenge p)] (hr : r ≤ 2^(8*p.msgBytes)) :
    average (fun z : Answer => mark (((baseCell q).set w z).routeHit hr q)) ≤
      tau p * largest (w.plan hr) := by
  cases q with
  | trial key m s c =>
    by_cases h : ∃ v, w.chosen v key
    · obtain ⟨v,hv⟩ := h
      let F := fun x : Trial p => mark (∃ a,
        decode p x = some a ∧ Covered p (List.ofFn (w.plan hr v)) a)
      have he : average F ≤ tau p * largest (w.plan hr) :=
        rate_against_plan (w.plan hr) v (fun _ h => h)
      rw [← (trial p).uniform F] at he
      apply le_trans _ he
      apply average_mono
      intro z
      apply mark_mono
      rintro ⟨v',hv',a,ha,hc⟩
      have eq : v' = v := hv.2 v' hv'.1
      subst v'
      rw [trialAt,base_read] at ha
      exact ⟨a,ha,hc⟩
    · apply average_le_of_le
      intro z
      rw [mark_false (by rintro ⟨v,hv,_⟩; exact h ⟨v,hv⟩)]
      exact zero_le
  | _ => exact average_le_of_le (fun _ => by simp [routeHit])

end World

namespace Focus

variable (a : Strategy p n) (i : ℕ) (w : World p n) (eth : p.eth)

def firstTime := live a i w ∧ (step a i w).fresh
def freshAt (u : Fin n) (v : World p n) :=
  firstTime a i v ∧ tag v.K u = (step a i v).query.tag
def pick := World.baseCell (n := n) (step a i w).query

include eth in
theorem fresh_step (h : firstTime a i w) (z : Answer) :
    let w' := (pick a i w).set w z
    firstTime a i w' ∧ step a i w' = step a i w := by
  unfold pick
  obtain ⟨hl,he⟩ := stable a i w h.1 (Related.fresh w _ eth _ h.2 z)
  exact ⟨⟨hl,he.symm ▸ h.2⟩,he⟩

include eth in
theorem fresh_at (u : Fin n) (h : freshAt a i u w) (z : Answer) :
    let w' := (pick a i w).set w z
    freshAt a i u w' ∧ pick a i w' = pick a i w := by
  obtain ⟨hl,he⟩ := fresh_step a i w eth h.1 z
  exact ⟨⟨hl,by rw [he]; exact h.2⟩,
    congrArg (fun t : Turn p n => World.baseCell t.query) he⟩

def outputTest (u : Fin n) (v : World p n) := v.outputHit u (step a i v).query
def vectorTest (u : Fin n) (v : World p n) := v.vectorHit u (step a i v).query
def routeTest (hr : r ≤ 2^(8*p.msgBytes)) (v : World p n) := v.routeHit hr (step a i v).query

include eth in
theorem output_all [Nonempty (Challenge p)] :
    prob (fun v => ∃ u, freshAt a i u v ∧ outputTest a i u v) ≤
      prefixRate n * unitRate p.bits := by
  apply Setup.eligible_union _ _ (fun v => (step a i v).query.tag) _ (fun _ _ h => h.2)
  intro u
  apply prob_charge _ _ (pick a i) (fun v => fresh_at a i v eth u)
  intro v hv
  apply le_trans _ (World.output_price v u (step a i v).query)
  apply average_mono
  intro z
  unfold outputTest
  rw [(fresh_step a i v eth hv.1 z).2]
  exact le_rfl

include eth in
theorem vector_all [Nonempty (Challenge p)] :
    prob (fun v => ∃ u, freshAt a i u v ∧ vectorTest a i u v) ≤
      prefixRate n * eta p := by
  apply Setup.eligible_union _ _ (fun v => (step a i v).query.tag) _ (fun _ _ h => h.2)
  intro u
  apply prob_charge _ _ (pick a i) (fun v => fresh_at a i v eth u)
  intro v hv
  apply le_trans _ (World.vector_price v u (step a i v).query)
  apply average_mono
  intro z
  unfold vectorTest
  rw [(fresh_step a i v eth hv.1 z).2]
  exact le_rfl

include eth in
theorem route_all [Nonempty (Challenge p)] (hr : r ≤ 2^(8*p.msgBytes)) :
    prob (fun v => firstTime a i v ∧ routeTest a i hr v) ≤ tau p * maxCover p n r := by
  let price := fun v : World p n => tau p * largest (v.plan hr)
  have hc := Cell.charge (firstTime a i) (routeTest a i hr) (pick a i)
    (fun v hv z => by
      obtain ⟨hl,he⟩ := fresh_step a i v eth hv z
      exact ⟨hl,congrArg (fun t : Turn p n => World.baseCell t.query) he⟩)
    price (by
      intro v hv
      apply le_trans _ (World.route_price v (step a i v).query hr)
      apply average_mono
      intro z
      unfold routeTest
      rw [(fresh_step a i v eth hv z).2]
      exact le_rfl)
  apply hc.trans
  have h : average price = tau p * maxCover p n r := by
    unfold price
    rw [average_const_mul,World.mean_plan]
  rw [← h]
  exact average_mono fun v => (mul_le_mul' (mark_le_one _) le_rfl).trans_eq (one_mul _)

end Focus
end Graft
end
end
