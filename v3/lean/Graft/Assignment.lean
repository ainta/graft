module
public import Graft.Vault

@[expose] public section

/-!
# Assigning private rows to actual hash inputs

An assignment records, for each user, which subjects occupied which
search slots. The theorem on dependence on lower ranks is the key
condition for recovering hidden entries in the oracle comparison.
-/

noncomputable section
namespace Graft
open Vault Pos
open scoped Classical

abbrev Assignment (p : Profile) (n : ℕ) := Fin n → Subject p → Option (Subject p)

variable {p : Profile} [Layout p] {n : ℕ}

def Assignment.Unique (A : Assignment p n) : Prop :=
  ∀ u j k m, A u j = some m → A u k = some m → j = k

namespace Assign

variable (S : Seeds n) (A : Assignment p n) (K : Vault p n) (u : Fin n)

def place : Ticket p → Option (Input p)
  | .derive => some (.derive (S u))
  | .batch b => some (Batch.query (S u) (tag K u) b)
  | .salt m => some (.salt (tag K u) (S u) m)
  | .node v => some (.hash (tag K u) (prescribed (labels K u) v))
  | .word i c =>
      if Search.Active (word K u i) c
      then some (.encode (tag K u) i (child K u i) c)
      else none
  | .route j c =>
      if Search.Active (route K u j) c then
        (A u j).map fun m => .trial (pk K u) m (saltFor K u m) c
      else none

theorem prior (K' : Vault p n) (k : Ticket p)
    (h : ∀ j : Ticket p, j.height < k.height → K (u,j) = K' (u,j)) :
    place S A K u k = place S A K' u k := by
  have ht (hk : 0 < k.height) : tag K u = tag K' u :=
    congrArg Expansion.domain.get (h .derive hk)
  have hl (v : Pos) (hv : Valid p v)
      (hvk : (Ticket.source (p := p) ⟨v,hv⟩).1.height < k.height) :
      labels K u v = labels K' u v := by
    rw [labels_valid K u hv,labels_valid K' u hv,h _ hvk]
  cases k with
  | derive => rfl
  | batch b => rw [place,place,ht (by simp [Ticket.height])]
  | salt m => rw [place,place,ht (by simp [Ticket.height])]
  | node v =>
    have he : prescribed (labels K u) v = prescribed (labels K' u) v := by
      apply Dag.prescribed_congr
      intro y hy
      apply hl y (children_valid p v.property.1 hy)
      apply lt_of_le_of_lt (Ticket.source_height _)
      exact Nat.add_lt_add_left (children_rank p v.property.1 hy) 2
    rw [place,place,he,ht (by simp [Ticket.height])]
  | word i c =>
    have he : child K u i = child K' u i :=
      hl _ (valid_encoded p i.isLt) (lt_of_lt_of_le (Ticket.source_lt _)
        (Nat.le_add_right _ _))
    have ha : Search.Active (word K u i) c ↔ Search.Active (word K' u i) c := by
      apply Search.active_congr
      intro j hj
      unfold word
      rw [h (.word i j) (Nat.add_lt_add_left hj _)]
    rw [place,place,he,ht (by simp [Ticket.height]),propext ha]
  | route j c =>
    have ha : Search.Active (route K u j) c ↔ Search.Active (route K' u j) c := by
      apply Search.active_congr
      intro i hi
      unfold route
      rw [h (.route j i) (Nat.add_lt_add_left hi _)]
    have hp : pk K u = pk K' u := by
      unfold pk publicKey
      rw [ht (by simp [Ticket.height]),hl _ (valid_root p)
        (lt_of_lt_of_le (Ticket.source_lt _) (Nat.le_add_right _ _))]
    have hs : saltFor K u = saltFor K' u := by
      funext m
      unfold saltFor
      rw [h (.salt m) (by simp only [Ticket.height]; omega)]
    rw [place,place,hp,hs,propext ha]

def program : Program (Key p n) (Input p) Expansion.Answer where
  atKey K key := place S A K key.1 key.2
  rank key := key.2.height
  prior K K' key h := prior S A K key.1 K' key.2 (fun j hj => h (key.1,j) hj)

def oracle (H : Table p) := (program S A).oracle K H

theorem active_word {i : LeafIndex p} {c : Counter}
    (h : Search.Active (word K u i) c) :
    place S A K u (.word i c) = some (.encode (tag K u) i (child K u i) c) := by
  rw [place,ite_eq_left h]

theorem active_route {j m : Subject p} {c : Counter} (hm : A u j = some m)
    (h : Search.Active (route K u j) c) :
    place S A K u (.route j c) = some (.trial (pk K u) m (saltFor K u m) c) := by
  rw [place,ite_eq_left h,hm]; rfl

section
variable {S A K} (sep : (program S A).Separated K) (H : Table p)
include sep

theorem assigned {k : Ticket p} {q : Input p} (h : place S A K u k = some q) :
    oracle S A K H q = K (u,k) :=
  Program.assigned _ sep _ (k := (u,k)) h

theorem domain_eq : domainAt (oracle S A K H) (S u) = tag K u := by
  rw [domainAt,assigned u sep H (k := .derive) (q := .derive (S u)) rfl]
  rfl

theorem salt_eq (m : Subject p) : saltAt (oracle S A K H) (S u) (tag K u) m = saltFor K u m := by
  rw [saltAt,assigned u sep H (k := .salt m) (q := .salt (tag K u) (S u) m) rfl]
  rfl

theorem resolved : Resolved (S u) (tag K u) (oracle S A K H) (labels K u) := by
  constructor
  · intro v
    rw [assigned u sep H (k := .batch (Origin.locate v).1) (q :=
      Batch.query (S u) (tag K u) (Origin.locate v).1) rfl,labels_origin]
  · intro v
    rw [assigned u sep H (k := .node v) (q :=
      .hash (tag K u) (prescribed (labels K u) v)) rfl,labels_site]
  · exact fun _ hv => labels_outside _ _ hv

theorem words : encodingAt (oracle S A K H) (tag K u) (labels K u) = encoding K u := by
  funext i
  symm
  apply Search.first_congr
  intro c hc
  have he := assigned u sep H (active_word S A K u hc)
  unfold wotsAtHash
  unfold child at he
  rw [he]
  rfl

theorem routes {m j : Subject p} (hj : A u j = some m) :
    Search.first (trialAt (oracle S A K H) (pk K u) m (saltFor K u m)) = accepted K u j := by
  symm
  apply Search.first_congr
  intro c hc
  rw [trialAt,assigned u sep H (active_route S A K u hj hc)]
  rfl

theorem keygen : eval (oracle S A K H) (Graft.keygen p (S u)) =
    (pk K u,S u,pk K u) :=
  keygen_eval _ _ _ _ (domain_eq u sep H) (resolved u sep H)

theorem subject (m : Tx p) :
    eval (oracle S A K H) (Graft.subject m) = eval H (Graft.subject m) := by
  apply (traceH_congr _ _).1
  intro q hq
  obtain ⟨x,rfl⟩ := subject_kind H _ hq
  apply Program.unassigned
  rintro ⟨⟨i,k⟩,h⟩
  change place S A K i k = some (.pre x) at h
  cases k with
  | batch b => cases b <;> simp [place,Batch.query] at h
  | word => simp only [place] at h; split at h <;> simp at h
  | route j c =>
    simp only [place] at h
    split at h
    · cases hm : A i j <;> simp [hm] at h
    · contradiction
  | _ => simp [place] at h

theorem sign {m : Tx p} {j : Subject p} (hj : A u j = some (eval H (Graft.subject m))) :
    eval (oracle S A K H) (Graft.sign (S u,pk K u) m) =
      signed K u (eval H (Graft.subject m)) j := by
  rw [sign_eval _ _ _ _ _ (resolved u sep H),subject sep H]
  have hs := salt_eq u sep H (eval H (Graft.subject m))
  change saltAt _ _ (pk K u).1 _ = _ at hs
  rw [hs]
  have hw := words u sep H
  change encodingAt _ (pk K u).1 _ = _ at hw
  rw [hw,routes u sep H hj]
  rfl

end
end Assign
end Graft
end
end
