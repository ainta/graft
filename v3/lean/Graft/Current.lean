module
public import Graft.WireTargets
public import Graft.CurrentModel
@[expose] public section
/-! GP5 byte endpoints in the post-PR #110 form of the security game. -/
namespace Graft.Current
open leanSphincs.Model
open scoped Classical

theorem single_p61 :
    Dec14.StronglyUnforgeable (Wire.scheme p61 (by decide)) 1 33_981_680
      {.direct,.verifier} 159 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.single_p61)

theorem many_p61_10 :
    Dec14.StronglyUnforgeable (Wire.scheme p61 (by decide)) (2^10) 33_981_680
      {.direct,.sign,.verifier} 155 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p61_10)

theorem many_p61_20 :
    Dec14.StronglyUnforgeable (Wire.scheme p61 (by decide)) (2^20) 33_981_680
      {.direct,.sign,.verifier} 151 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p61_20)

theorem many_p61_30 :
    Dec14.StronglyUnforgeable (Wire.scheme p61 (by decide)) (2^30) 33_981_680
      {.direct,.sign,.verifier} 147 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p61_30)

theorem many_p61_40 :
    Dec14.StronglyUnforgeable (Wire.scheme p61 (by decide)) (2^40) 33_981_680
      {.direct,.sign,.verifier} 144 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p61_40)

theorem all_p61 (d : ℕ) :
    Dec14.StronglyUnforgeable (Wire.scheme p61 (by decide)) (2^d) 33_981_680
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  Dec14.of_singleton _ _ _ _ _ (Wire.all_p61 d)

theorem single_p62 :
    Dec14.StronglyUnforgeable (Wire.scheme p62 (by decide)) 1 33_981_680
      {.direct,.verifier} 159 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.single_p62)

theorem many_p62_10 :
    Dec14.StronglyUnforgeable (Wire.scheme p62 (by decide)) (2^10) 33_981_680
      {.direct,.sign,.verifier} 155 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p62_10)

theorem many_p62_20 :
    Dec14.StronglyUnforgeable (Wire.scheme p62 (by decide)) (2^20) 33_981_680
      {.direct,.sign,.verifier} 151 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p62_20)

theorem many_p62_30 :
    Dec14.StronglyUnforgeable (Wire.scheme p62 (by decide)) (2^30) 33_981_680
      {.direct,.sign,.verifier} 147 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p62_30)

theorem many_p62_40 :
    Dec14.StronglyUnforgeable (Wire.scheme p62 (by decide)) (2^40) 33_981_680
      {.direct,.sign,.verifier} 144 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p62_40)

theorem all_p62 (d : ℕ) :
    Dec14.StronglyUnforgeable (Wire.scheme p62 (by decide)) (2^d) 33_981_680
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  Dec14.of_singleton _ _ _ _ _ (Wire.all_p62 d)

theorem single_p63 :
    Dec14.StronglyUnforgeable (Wire.scheme p63 (by decide)) 1 33_981_680
      {.direct,.verifier} 159 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.single_p63)

theorem many_p63_10 :
    Dec14.StronglyUnforgeable (Wire.scheme p63 (by decide)) (2^10) 33_981_680
      {.direct,.sign,.verifier} 155 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p63_10)

theorem many_p63_20 :
    Dec14.StronglyUnforgeable (Wire.scheme p63 (by decide)) (2^20) 33_981_680
      {.direct,.sign,.verifier} 151 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p63_20)

theorem many_p63_30 :
    Dec14.StronglyUnforgeable (Wire.scheme p63 (by decide)) (2^30) 33_981_680
      {.direct,.sign,.verifier} 147 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p63_30)

theorem many_p63_40 :
    Dec14.StronglyUnforgeable (Wire.scheme p63 (by decide)) (2^40) 33_981_680
      {.direct,.sign,.verifier} 144 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p63_40)

theorem all_p63 (d : ℕ) :
    Dec14.StronglyUnforgeable (Wire.scheme p63 (by decide)) (2^d) 33_981_680
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  Dec14.of_singleton _ _ _ _ _ (Wire.all_p63 d)

theorem single_p64 :
    Dec14.StronglyUnforgeable (Wire.scheme p64 (by decide)) 1 33_981_680
      {.direct,.verifier} 159 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.single_p64)

theorem many_p64_10 :
    Dec14.StronglyUnforgeable (Wire.scheme p64 (by decide)) (2^10) 33_981_680
      {.direct,.sign,.verifier} 155 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p64_10)

theorem many_p64_20 :
    Dec14.StronglyUnforgeable (Wire.scheme p64 (by decide)) (2^20) 33_981_680
      {.direct,.sign,.verifier} 151 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p64_20)

theorem many_p64_30 :
    Dec14.StronglyUnforgeable (Wire.scheme p64 (by decide)) (2^30) 33_981_680
      {.direct,.sign,.verifier} 147 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p64_30)

theorem many_p64_40 :
    Dec14.StronglyUnforgeable (Wire.scheme p64 (by decide)) (2^40) 33_981_680
      {.direct,.sign,.verifier} 144 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p64_40)

theorem all_p64 (d : ℕ) :
    Dec14.StronglyUnforgeable (Wire.scheme p64 (by decide)) (2^d) 33_981_680
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  Dec14.of_singleton _ _ _ _ _ (Wire.all_p64 d)

theorem single_p65 :
    Dec14.StronglyUnforgeable (Wire.scheme p65 (by decide)) 1 33_981_680
      {.direct,.verifier} 159 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.single_p65)

theorem many_p65_10 :
    Dec14.StronglyUnforgeable (Wire.scheme p65 (by decide)) (2^10) 33_981_680
      {.direct,.sign,.verifier} 155 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p65_10)

theorem many_p65_20 :
    Dec14.StronglyUnforgeable (Wire.scheme p65 (by decide)) (2^20) 33_981_680
      {.direct,.sign,.verifier} 151 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p65_20)

theorem many_p65_30 :
    Dec14.StronglyUnforgeable (Wire.scheme p65 (by decide)) (2^30) 33_981_680
      {.direct,.sign,.verifier} 147 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p65_30)

theorem many_p65_40 :
    Dec14.StronglyUnforgeable (Wire.scheme p65 (by decide)) (2^40) 33_981_680
      {.direct,.sign,.verifier} 144 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p65_40)

theorem all_p65 (d : ℕ) :
    Dec14.StronglyUnforgeable (Wire.scheme p65 (by decide)) (2^d) 33_981_680
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  Dec14.of_singleton _ _ _ _ _ (Wire.all_p65 d)

theorem single_p67 :
    Dec14.StronglyUnforgeable (Wire.scheme p67 (by decide)) 1 33_981_680
      {.direct,.verifier} 159 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.single_p67)

theorem many_p67_10 :
    Dec14.StronglyUnforgeable (Wire.scheme p67 (by decide)) (2^10) 33_981_680
      {.direct,.sign,.verifier} 155 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p67_10)

theorem many_p67_20 :
    Dec14.StronglyUnforgeable (Wire.scheme p67 (by decide)) (2^20) 33_981_680
      {.direct,.sign,.verifier} 151 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p67_20)

theorem many_p67_30 :
    Dec14.StronglyUnforgeable (Wire.scheme p67 (by decide)) (2^30) 33_981_680
      {.direct,.sign,.verifier} 147 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p67_30)

theorem many_p67_40 :
    Dec14.StronglyUnforgeable (Wire.scheme p67 (by decide)) (2^40) 33_981_680
      {.direct,.sign,.verifier} 144 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p67_40)

theorem all_p67 (d : ℕ) :
    Dec14.StronglyUnforgeable (Wire.scheme p67 (by decide)) (2^d) 33_981_680
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  Dec14.of_singleton _ _ _ _ _ (Wire.all_p67 d)

end Graft.Current
end
