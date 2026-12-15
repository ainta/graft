module
public import Graft.SignMode
public import Graft.WireSecurity
public import Graft.Correctness
public import Graft.AllCalls
@[expose] public section

/-! GP5 byte-string statements with the Automated quota. -/
noncomputable section
namespace Graft.Wire
open leanSphincs.Model
open scoped Classical
set_option exponentiation.threshold 1024

theorem single_p61 :
    StronglyUnforgeable (scheme p61 (by decide)) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 :=
  security p61 (by decide) Rpm.single_p61

theorem many_p61_10 :
    StronglyUnforgeable (scheme p61 (by decide)) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 :=
  security p61 (by decide) Rpm.many_p61_10

theorem many_p61_20 :
    StronglyUnforgeable (scheme p61 (by decide)) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 :=
  security p61 (by decide) Rpm.many_p61_20

theorem many_p61_30 :
    StronglyUnforgeable (scheme p61 (by decide)) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 :=
  security p61 (by decide) Rpm.many_p61_30

theorem many_p61_40 :
    StronglyUnforgeable (scheme p61 (by decide)) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 :=
  security p61 (by decide) Rpm.many_p61_40

theorem all_p61 (d : ℕ) :
    StronglyUnforgeable (scheme p61 (by decide)) (2^d) [({.signTarget},33_981_680)]
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  all_calls _ single_p61 d

theorem single_p62 :
    StronglyUnforgeable (scheme p62 (by decide)) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 :=
  security p62 (by decide) Rpm.single_p62

theorem many_p62_10 :
    StronglyUnforgeable (scheme p62 (by decide)) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 :=
  security p62 (by decide) Rpm.many_p62_10

theorem many_p62_20 :
    StronglyUnforgeable (scheme p62 (by decide)) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 :=
  security p62 (by decide) Rpm.many_p62_20

theorem many_p62_30 :
    StronglyUnforgeable (scheme p62 (by decide)) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 :=
  security p62 (by decide) Rpm.many_p62_30

theorem many_p62_40 :
    StronglyUnforgeable (scheme p62 (by decide)) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 :=
  security p62 (by decide) Rpm.many_p62_40

theorem all_p62 (d : ℕ) :
    StronglyUnforgeable (scheme p62 (by decide)) (2^d) [({.signTarget},33_981_680)]
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  all_calls _ single_p62 d

theorem single_p63 :
    StronglyUnforgeable (scheme p63 (by decide)) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 :=
  security p63 (by decide) Rpm.single_p63

theorem many_p63_10 :
    StronglyUnforgeable (scheme p63 (by decide)) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 :=
  security p63 (by decide) Rpm.many_p63_10

theorem many_p63_20 :
    StronglyUnforgeable (scheme p63 (by decide)) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 :=
  security p63 (by decide) Rpm.many_p63_20

theorem many_p63_30 :
    StronglyUnforgeable (scheme p63 (by decide)) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 :=
  security p63 (by decide) Rpm.many_p63_30

theorem many_p63_40 :
    StronglyUnforgeable (scheme p63 (by decide)) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 :=
  security p63 (by decide) Rpm.many_p63_40

theorem all_p63 (d : ℕ) :
    StronglyUnforgeable (scheme p63 (by decide)) (2^d) [({.signTarget},33_981_680)]
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  all_calls _ single_p63 d

theorem single_p64 :
    StronglyUnforgeable (scheme p64 (by decide)) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 :=
  security p64 (by decide) Rpm.single_p64

theorem many_p64_10 :
    StronglyUnforgeable (scheme p64 (by decide)) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 :=
  security p64 (by decide) Rpm.many_p64_10

theorem many_p64_20 :
    StronglyUnforgeable (scheme p64 (by decide)) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 :=
  security p64 (by decide) Rpm.many_p64_20

theorem many_p64_30 :
    StronglyUnforgeable (scheme p64 (by decide)) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 :=
  security p64 (by decide) Rpm.many_p64_30

theorem many_p64_40 :
    StronglyUnforgeable (scheme p64 (by decide)) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 :=
  security p64 (by decide) Rpm.many_p64_40

theorem all_p64 (d : ℕ) :
    StronglyUnforgeable (scheme p64 (by decide)) (2^d) [({.signTarget},33_981_680)]
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  all_calls _ single_p64 d

theorem single_p65 :
    StronglyUnforgeable (scheme p65 (by decide)) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 :=
  security p65 (by decide) Rpm.single_p65

theorem many_p65_10 :
    StronglyUnforgeable (scheme p65 (by decide)) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 :=
  security p65 (by decide) Rpm.many_p65_10

theorem many_p65_20 :
    StronglyUnforgeable (scheme p65 (by decide)) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 :=
  security p65 (by decide) Rpm.many_p65_20

theorem many_p65_30 :
    StronglyUnforgeable (scheme p65 (by decide)) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 :=
  security p65 (by decide) Rpm.many_p65_30

theorem many_p65_40 :
    StronglyUnforgeable (scheme p65 (by decide)) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 :=
  security p65 (by decide) Rpm.many_p65_40

theorem all_p65 (d : ℕ) :
    StronglyUnforgeable (scheme p65 (by decide)) (2^d) [({.signTarget},33_981_680)]
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  all_calls _ single_p65 d

theorem single_p67 :
    StronglyUnforgeable (scheme p67 (by decide)) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 :=
  security p67 (by decide) Rpm.single_p67

theorem many_p67_10 :
    StronglyUnforgeable (scheme p67 (by decide)) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 :=
  security p67 (by decide) Rpm.many_p67_10

theorem many_p67_20 :
    StronglyUnforgeable (scheme p67 (by decide)) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 :=
  security p67 (by decide) Rpm.many_p67_20

theorem many_p67_30 :
    StronglyUnforgeable (scheme p67 (by decide)) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 :=
  security p67 (by decide) Rpm.many_p67_30

theorem many_p67_40 :
    StronglyUnforgeable (scheme p67 (by decide)) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 :=
  security p67 (by decide) Rpm.many_p67_40

theorem all_p67 (d : ℕ) :
    StronglyUnforgeable (scheme p67 (by decide)) (2^d) [({.signTarget},33_981_680)]
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  all_calls _ single_p67 d

end Graft.Wire
end
end
