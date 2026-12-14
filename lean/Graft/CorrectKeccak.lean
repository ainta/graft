module
public import Graft.CorrectSwap
public import Graft.Transfer
public import Proof.Transfer.Lanes

@[expose] public section

/-!
# One-block inputs and the uniform 256-bit projection

The two searches each use a distinct Keccak-256 input for each counter.
The actual permutation acts on 25 lanes. The upstream lane equivalence
identifies the projection onto the first 32 bytes as a uniform coordinate.
-/

noncomputable section
namespace Graft.Correct
open leanSphincs leanSphincs.Model leanSphincs.Keccak ENNReal
open scoped Classical

def stateDigest : Cell KeccakState (Bits 256) :=
  (Cell.through Lanes.stateEquiv).comp <| Cell.first.comp <| Cell.first.comp <|
    (Cell.through Transfer.RateBytes.splitEquiv).comp <| Cell.first.comp <|
    Cell.through Bytes.digest

def absorbed (m : Bytes) : KeccakState :=
  let s := Vector.replicate 25 (0:UInt64)
  Vector.ofFn fun i : Fin 25 => if i.val < 17 then
    lane s i ^^^ littleEndianLane (padBlock padFirst m) i else lane s i

theorem digest_short (π : Rpm.Pi) (m : Bytes) (h : m.length < 136) :
    Bytes.digest (Rpm.kVal π m) = stateDigest.get (π (absorbed m)) := by
  rw [Rpm.kVal,keccak256With,show m.length / rate = 0 from Nat.div_eq_of_lt h,absorbWith]
  let s := π (absorbed m)
  change Bytes.digest (Digest256.toBytes #v[lane s 0,lane s 1,lane s 2,lane s 3]) = _
  rw [Lanes.digestLanes_eq,Lanes.toBytes_ofRpm,Lanes.rateBytes_eq]
  rfl

theorem absorbed_inj {x y : Bytes} (hx : x.length < 136) (hy : y.length < 136)
    (e : absorbed x = absorbed y) : x = y := by
  have h := congrArg Lanes.KState.toRpm e
  simp only [absorbed,Lanes.toRpm_absorbInput] at h
  have h' := congrArg Transfer.KBlock.toBytes (Transfer.absorb_injective _ h)
  rw [Transfer.KBlock.toBytes_ofBytes (Lanes.length_padBlock _ _ hx),
    Transfer.KBlock.toBytes_ofBytes (Lanes.length_padBlock _ _ hy),
    ← Lanes.padBytes_eq_padBlock _ _ hx,← Lanes.padBytes_eq_padBlock _ _ hy] at h'
  have hp := congrArg Transfer.stripPad h'
  rwa [Transfer.stripPad_padBytes (by decide : padFirst ≠ 0),
    Transfer.stripPad_padBytes (by decide : padFirst ≠ 0)] at hp

theorem k_miss_all {K : ℕ} (m : Fin K → Bytes) (hm : Function.Injective m)
    (short : ∀ i, (m i).length < 136) (bad : Bits 256 → Prop) :
    prob (fun π : Rpm.Pi => ∀ i, bad (Bytes.digest (Rpm.kVal π (m i)))) ≤
    (prob bad)^K := by
  have hinj : Function.Injective (fun i => absorbed (m i)) :=
    fun i j h => hm (absorbed_inj (short i) (short j) h)
  have h := miss_all _ (fun s => bad (stateDigest.get s)) hinj
  have hp : prob (fun s => bad (stateDigest.get s)) = prob bad :=
    stateDigest.uniform (fun b => mark (bad b))
  rw [hp] at h
  simpa only [digest_short _ _ (short _)] using h

end Graft.Correct
end
end
