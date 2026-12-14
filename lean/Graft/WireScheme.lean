module
public import Graft.WireCodec
public import Graft.Hashing
public import Model.Correctness

@[expose] public section

/-!
# The GP3 scheme on external byte strings

Key generation returns the 36-byte public key. The signer consumes a
36-byte message and returns the canonical signature bytes on success.
Verification rejects malformed keys and signatures before any hash call.
-/

noncomputable section
namespace Graft.Wire
open leanSphincs.Model leanSphincs.Transfer OracleComp OracleSpec

section Generic
variable {Seed₀ Seed₁ PK SK M₀ M₁ Sig : Type}
variable (old : SignatureScheme Seed₀ PK SK M₀ Sig)
  (se : Seed₁ ≃ Seed₀) (me : M₁ ≃ M₀) (k : Field PK) (s : Field Sig)

def encode : SignatureScheme Seed₁ Bytes SK M₁ Bytes where
  sampleSeed := se.symm <$> old.sampleSeed
  generateKeys x := Prod.map k.put id <$> old.generateKeys (se x)
  sign sk m := Option.map s.put <$> old.sign sk (me m)
  verify pk m σ := match k.get pk, s.get σ with
    | some key, some sig => old.verify key (me m) sig
    | _, _ => pure false

theorem verify_encoded (pk : PK) (m : M₁) (σ : Sig) :
    (encode old se me k s).verify (k.put pk) m (s.put σ) = old.verify pk (me m) σ := by
  simp only [encode,Field.roundtrip]

theorem correctness_game (a : OracleComp RandomPermutationOracles (Seed₁ × M₁)) :
    correctnessGame (encode old se me k s) a =
      correctnessGame old (Prod.map se me <$> a) := by
  rw [correctnessGame,correctnessGame,bind_map_left]
  congr 1
  funext z
  obtain ⟨x,m⟩ := z
  simp only [encode,Prod.map_apply,bind_map_left]
  congr 1
  funext keys
  obtain ⟨pk,sk⟩ := keys
  congr 1
  funext response
  cases response <;> simp only [Option.map,Prod.map_apply,Field.roundtrip]

theorem correct {failure : ℕ → ENNReal} (h : leanSphincs.Model.Correct old failure) :
    leanSphincs.Model.Correct (encode old se me k s) failure := by
  intro q hq a ha
  rw [correctness_game]
  exact h q hq _ (isWeightBound_map _ ha)

end Generic

abbrev Message := Vector UInt8 36
abbrev SeedBytes := Vector UInt8 32

set_option exponentiation.threshold 512 in
def subjectBytes {p : Profile} (eth : p.eth) : Message ≃ Subject p :=
  ((Bytes.vector 36).trans (Bytes.big 36)).trans
    (finCongr (by rw [Profile.msgBytes,ite_eq_left eth]))

def message {p : Profile} (eth : p.eth) : Message ≃ Tx p where
  toFun m := .fixed eth (subjectBytes eth m)
  invFun
    | .fixed _ x => (subjectBytes eth).symm x
    | .raw h _ => False.elim (h eth)
  left_inv _ := Equiv.symm_apply_apply _ _
  right_inv m := by
    cases m with
    | fixed h x => simp only [Equiv.apply_symm_apply]
    | raw h _ => exact False.elim (h eth)

def scheme (p : Profile) [Layout p] (eth : p.eth) :
    SignatureScheme SeedBytes Bytes (SecretKey p) Message Bytes :=
  encode (Rpm.scheme p) Bytes.digest (message eth) (key p) (signature p)

def zero (p : Profile) : Signature p :=
  ⟨0,0,0,fun _ _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩

end Graft.Wire
end
end
