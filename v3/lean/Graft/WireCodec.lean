module
public import Graft.WireFields
public import Graft.Signature

@[expose] public section

/-!
# Canonical wire encodings of the public key and signature

The first 32 signature bytes are the salt and two big-endian counters.
The rest is a single bit stream. Only the end of this stream is padded,
so no octet-alignment bits leak in between successive 162-bit labels.
-/

noncomputable section
namespace Graft.Wire
open leanSphincs.Transfer

/-- The first element contributes the most significant block. -/
def rank (b n : ℕ) : (Fin n → Bits b) ≃ Bits (b*n) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans
    (finFunctionFinEquiv.trans (finCongr (by rw [pow_mul])))

theorem rank_val {b n : ℕ} (x : Fin n → Bits b) :
    (rank b n x).val = ∑ i, (x i).val * (2^b)^(n - (i.val + 1)) := by
  change (finFunctionFinEquiv (fun i => x i.rev)).val = _
  rw [finFunctionFinEquiv_apply,← Equiv.sum_comp (Fin.revPerm (n := n)) (fun i => (x i.rev).val * (2^b)^i.val)]
  simp only [Fin.revPerm_apply,Fin.rev_rev,Fin.val_rev]

theorem big_val {n : ℕ} (x : Octets n) :
    (Bytes.big n x).val = ∑ i, (x i).toNat * 256^(n - (i.val + 1)) := by
  change (finFunctionFinEquiv (fun i => uInt8EquivFin (x i.rev))).val = _
  rw [finFunctionFinEquiv_apply,← Equiv.sum_comp (Fin.revPerm (n := n))
    (fun i => (uInt8EquivFin (x i.rev)).val * 256^i.val)]
  simp only [Fin.revPerm_apply,Fin.rev_rev,Fin.val_rev]
  rfl

def flatten (p : Profile) : Openings p ≃ (Fin (p.r * (p.L + p.g)) → Label p) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

theorem flatten_at {p : Profile} (x : Openings p) (i : Fin p.r) (j : Coord p) :
    flatten p x (finProdFinEquiv (i,j)) = x i j := by
  change x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

theorem flatten_order {p : Profile} (x : Openings p) :
    List.ofFn (flatten p x) = (List.ofFn fun i => List.ofFn (x i)).flatten := by
  rw [List.ofFn_mul]
  congr 2
  funext i
  congr 1
  funext j
  refine (congrArg (flatten p x) ?_).trans (flatten_at x i j)
  apply Fin.ext
  rw [finProdFinEquiv_apply_val]
  simp only [Nat.mul_comm, Nat.add_comm]

abbrev Payload (p : Profile) :=
  Openings p × (Fin p.u → Label p) × (Fin p.b → Label p) ×
    (Fin p.z → Label p) × (Fin p.a → Label p)

def count (p : Profile) := p.r * (p.L + p.g) + (p.u + (p.b + (p.z + p.a)))

def join (p : Profile) : Payload p ≃ (Fin (count p) → Label p) :=
  ((flatten p).prodCongr (((Equiv.refl _).prodCongr
    (((Equiv.refl _).prodCongr (Fin.appendEquiv _ _)).trans
      (Fin.appendEquiv _ _))).trans (Fin.appendEquiv _ _))).trans (Fin.appendEquiv _ _)

def fields (p : Profile) : Signature p ≃ Salt × Counter × Counter × Payload p where
  toFun s := (s.salt,s.counter,s.wcounter,s.openings,s.owners,s.bottom,s.chains,s.top)
  invFun t := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1,t.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def points {p : Profile} (s : Signature p) : Fin (count p) → Label p :=
  join p (fields p s).2.2.2

theorem points_order {p : Profile} (s : Signature p) :
    List.ofFn (points s) = (List.ofFn fun i => List.ofFn (s.openings i)).flatten ++
      (List.ofFn s.owners ++ (List.ofFn s.bottom ++ (List.ofFn s.chains ++ List.ofFn s.top))) := by
  change List.ofFn (Fin.append (flatten p s.openings)
    (Fin.append s.owners (Fin.append s.bottom (Fin.append s.chains s.top)))) = _
  simp only [List.ofFn_fin_append,flatten_order]

def key (p : Profile) : Field (PublicKey p) :=
  (Field.word 19).pair (Field.padded p.bits)

def payload (p : Profile) : Field (Payload p) :=
  (Field.padded (p.bits * count p)).equiv ((join p).trans (rank p.bits _))

def signature (p : Profile) : Field (Signature p) :=
  ((Field.word 24).pair ((Field.word 4).pair ((Field.word 4).pair (payload p)))).equiv
    (fields p)

theorem key_put {p : Profile} (k : PublicKey p) :
    (key p).put k = Bytes.pack 19 k.1 ++ Bytes.label p k.2 := rfl

theorem signature_put {p : Profile} (s : Signature p) :
    (signature p).put s = Bytes.pack 24 s.salt ++ (Bytes.pack 4 s.counter ++
      (Bytes.pack 4 s.wcounter ++ (Field.padded (p.bits * count p)).put
        (rank p.bits (count p) (points s)))) := rfl

theorem key_size (p : Profile) : (key p).size = 19 + p.width := rfl

theorem signature_size (p : Profile) :
    (signature p).size = 32 + (p.bits * count p + 7) / 8 := by
  change 24 + (4 + (4 + Field.width (p.bits * count p))) = 32 + Field.width (p.bits * count p)
  omega

end Graft.Wire
end
end
