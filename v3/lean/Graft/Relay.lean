module
public import Graft.RelayPower2
@[expose] public section

/-! The local shape, owner set and occupancy distribution are shared with Core.
The placement of the binding layer changes. Recheck local probabilities, setup
bounds, byte costs and all public game statements for this separate profile. -/
noncomputable section
namespace Graft
open leanSphincs.Model ENNReal
open scoped Classical
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1024

namespace Local
open PathMean
theorem law_p68 : LocalLaw p68 (tableFrom p68 oneP67 pairP67) 8 8 := by
  refine Pack.law oneP67 pairP67 checked_p68_one ?_
  intro k d hk hd
  rcases hk with rfl|rfl
  · exact checked_p68_1 d hd
  · exact checked_p68_2 d hd

end Local
namespace Lane
open Graft.Local Graft.PathMean
private theorem relay_table_eq (P : Input) (p : Profile) (hl : P.L = p.L)
    (hn : P.words = Local.n p) :
    P.table = tableFrom p P.one P.pair := by
  simp only [Input.table,Input.den,Input.t,tableFrom,Local.den,hl,hn]

private theorem rows_p68 : inputP67.rowsTest = true := by decide +kernel
private theorem roots_p68 : inputP67.rootsTest = true := by decide +kernel

theorem tested_p68 : inputP67.Verified p68 := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_p68,Input.roots_fit roots_p68⟩
  rw [relay_table_eq inputP67 p68 rfl (by decide +kernel)]
  exact law_p68

end Lane

namespace Rpm
open Lane Second Codec

private theorem levels_p68 : CheckedTiers p68 72 44 uP67 vP67 := by
  let _ := Local.inhabited_word p68
  exact checked_tiers tested_p68 (by decide) first_p67_checked joint_p67_checked (by decide +kernel)

theorem single_p68 :
    StronglyUnforgeable (scheme p68) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 := by
  let _ := Local.inhabited_word p68
  apply automated_single (k := 581683063511917) (c := 66584599761) parameters_p68
  · exact levels_p68.single (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p68]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p68_10 :
    StronglyUnforgeable (scheme p68) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 := by
  let _ := Local.inhabited_word p68
  apply automated_many (k := 19121456113619481) (c := 2188811368318) parameters_p68 (by decide) (by decide)
  · exact levels_p68.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p68]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p68_20 :
    StronglyUnforgeable (scheme p68) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 := by
  let _ := Local.inhabited_word p68
  apply automated_many (k := 611886595635910198) (c := 70041963786162) parameters_p68 (by decide) (by decide)
  · exact levels_p68.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p68]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p68_30 :
    StronglyUnforgeable (scheme p68) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 := by
  let _ := Local.inhabited_word p68
  apply automated_many (k := 19580371060438023466) (c := 2241342841167357) parameters_p68 (by decide) (by decide)
  · exact levels_p68.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p68]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p68_40 :
    StronglyUnforgeable (scheme p68) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 := by
  let _ := Local.inhabited_word p68
  apply automated_many (k := 626571874025047439917) (c := 71722970927775576) parameters_p68 (by decide) (by decide)
  · exact levels_p68.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p68]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

end Rpm

namespace Wire

theorem correct_p68 : leanSphincs.Model.Correct (scheme p68 (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_p68

theorem sizes_p68 : (key p68).size = 40 ∧ (signature p68).size = 3981 := by
  rw [key_size,signature_size]; decide +kernel

theorem single_p68 :
    StronglyUnforgeable (scheme p68 (by decide)) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 :=
  security p68 (by decide) Rpm.single_p68

theorem many_p68_10 :
    StronglyUnforgeable (scheme p68 (by decide)) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 :=
  security p68 (by decide) Rpm.many_p68_10

theorem many_p68_20 :
    StronglyUnforgeable (scheme p68 (by decide)) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 :=
  security p68 (by decide) Rpm.many_p68_20

theorem many_p68_30 :
    StronglyUnforgeable (scheme p68 (by decide)) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 :=
  security p68 (by decide) Rpm.many_p68_30

theorem many_p68_40 :
    StronglyUnforgeable (scheme p68 (by decide)) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 :=
  security p68 (by decide) Rpm.many_p68_40

theorem all_p68 (d : ℕ) :
    StronglyUnforgeable (scheme p68 (by decide)) (2^d) [({.signTarget},33_981_680)]
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  all_calls _ single_p68 d

end Wire

namespace Current

theorem single_p68 :
    Dec14.StronglyUnforgeable (Wire.scheme p68 (by decide)) 1 33_981_680
      {.direct,.verifier} 159 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.single_p68)

theorem many_p68_10 :
    Dec14.StronglyUnforgeable (Wire.scheme p68 (by decide)) (2^10) 33_981_680
      {.direct,.sign,.verifier} 155 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p68_10)

theorem many_p68_20 :
    Dec14.StronglyUnforgeable (Wire.scheme p68 (by decide)) (2^20) 33_981_680
      {.direct,.sign,.verifier} 151 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p68_20)

theorem many_p68_30 :
    Dec14.StronglyUnforgeable (Wire.scheme p68 (by decide)) (2^30) 33_981_680
      {.direct,.sign,.verifier} 147 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p68_30)

theorem many_p68_40 :
    Dec14.StronglyUnforgeable (Wire.scheme p68 (by decide)) (2^40) 33_981_680
      {.direct,.sign,.verifier} 144 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p68_40)

theorem all_p68 (d : ℕ) :
    Dec14.StronglyUnforgeable (Wire.scheme p68 (by decide)) (2^d) 33_981_680
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  Dec14.of_singleton _ _ _ _ _ (Wire.all_p68 d)

end Current
end Graft
end
end
