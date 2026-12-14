module
public import Graft.Game
public import Proof.MultiUser.Plain
public import Proof.Transfer.AdvBudget

@[expose] public section

/-!
# Byte-level instantiation of the two sponges

The oracle visible to the implementation evaluates the canonical byte
string for a role. Keccak-256 returns the big-endian digest. SHAKE256
returns the requested prefix, zero-padded internally. Both use the same
public permutation in `scheme`. The signing transcript charges repeated
and unsuccessful attempts to the user who requested them.
-/

noncomputable section
namespace Graft.Rpm

open OracleComp OracleSpec Expansion leanSphincs.Model leanSphincs.Transfer
open leanSphincs.MultiUser
open scoped Classical

abbrev Dgst := Bits 256
abbrev Read := Fin (maxBytes+1)
abbrev blocks := (maxBytes+135)/136
abbrev Two := TwoHashSpec Dgst Xof Read
abbrev SWorld := leanSphincs.Transfer.World Dgst Xof
abbrev Req (p : Profile) (n : ℕ) := Fin n × Tx p
abbrev Resp (p : Profile) := Option (Signature p)
abbrev UserKeys (p : Profile) (n : ℕ) := Fin n → SecretKey p
abbrev Logs (p : Profile) (n : ℕ) := (Req p n →ₒ Resp p).QueryLog
abbrev AWorld (p : Profile) (n : ℕ) := SWorld + (Req p n →ₒ Resp p)
abbrev Main (p : Profile) (n : ℕ) :=
  Public p n → OracleComp (AWorld p n) (Claim p n)
abbrev PiWorld (p : Profile) (n : ℕ) := RandomPermutationOracles + (Req p n →ₒ Resp p)
abbrev PiMain (p : Profile) (n : ℕ) :=
  Public p n → OracleComp (PiWorld p n) (Claim p n)

def reader : XofReading Xof Read 136 blocks maxBytes where
  e₂ := Bytes.vector maxBytes
  len k := k.val
  cut k := Expansion.cut k.val
  rd _ xs := fun i => xs[i.val]?.getD 0
  len_le k := Nat.le_of_lt_succ k.isLt
  le_blocks := by decide
  rate_pos := by decide
  long_pos := by decide
  cut_eq k w := by
    funext i
    by_cases h : i.val < k.val
    · have hi : i.val < w.toList.length := by simp
      simp only [Expansion.cut, ite_eq_left h,List.getElem?_take,List.getElem?_eq_getElem hi,
        Option.getD_some]
      rfl
    · simp [Expansion.cut,h]

variable {p : Profile} [Layout p] {n r : ℕ} {X Y : Type}

def hash : QueryImpl (HashSpec p) (OracleComp Two) :=
  fun q =>
    if q.usesX then
      (fun x : Xof => (0,x)) <$>
        liftM (Two.query (.inr (q.bytes,⟨q.read,Nat.lt_succ_of_le q.read_bound⟩)))
    else
      (fun d : Dgst => (d,0)) <$> liftM (Two.query (.inl q.bytes))

def compile (a : Algo p X) := simulateQ hash a

def overPi (a : Algo p X) :=
  simulateQ (twoHashOverPermutation Bytes.digest reader.len reader.rd) (compile a)

def scheme (p : Profile) [Layout p] :
    SignatureScheme Seed (PublicKey p) (SecretKey p) (Tx p) (Signature p) where
  sampleSeed := $ᵗ Seed
  generateKeys s := overPi (keygen p s)
  sign sk msg := overPi (Graft.sign sk msg)
  verify pk msg σ := overPi (Graft.verify pk msg σ)

def users (p : Profile) [Layout p] (n r : ℕ) :
    SchemeWithTwoHashes Dgst Xof Read (Seeds n) (Public p n) (UserKeys p n) (Req p n)
      (Resp p) (Claim p n) where
  sample := Fin.mOfFn n fun _ => $ᵗ Seed
  keygen S := splitKeys <$> Fin.mOfFn n fun u => compile (keygen p (S u))
  sign sk req := compile (Graft.sign (sk req.1) req.2)
  verify pk f := compile (Graft.verify (pk f.1) f.2.1 f.2.2)
  win := usersWinning r

theorem users_eq :
    usersWithWin (scheme p) n r =
      (users p n r).overPermutation Bytes.digest reader.len reader.rd := by
  simp only [usersWithWin, SchemeWithTwoHashes.overPermutation, users, SchemeWithWin.mk.injEq]
  refine ⟨rfl,?_,rfl,rfl,trivial⟩
  funext S
  rw [simulateQ_map,simulateQ_mOfFn]
  rfl

end Graft.Rpm
end
end
