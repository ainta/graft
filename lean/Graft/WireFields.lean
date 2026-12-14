module
public import Graft.Bytes

@[expose] public section

/-!
# Fixed-width fields for the GP3 external wire format

A parser succeeds exactly on its encoder's output. Concatenation consumes
the full suffix, and a partial final byte must have zero low padding.
All integers and fixed-width bit strings are big endian.
-/

namespace Graft.Wire

structure Field (A : Type) where
  size : ℕ
  put : A → Bytes
  get : Bytes → Option A
  length : ∀ a, (put a).length = size
  canonical : ∀ bs a, get bs = some a ↔ put a = bs

namespace Field
variable {A B : Type}

@[simp] theorem roundtrip (f : Field A) (a : A) : f.get (f.put a) = some a :=
  (f.canonical _ _).mpr rfl

theorem injective (f : Field A) : Function.Injective f.put := by
  intro x y he
  exact Option.some.inj ((f.roundtrip x).symm.trans
    ((congrArg f.get he).trans (f.roundtrip y)))

theorem wrong_length (f : Field A) (bs : Bytes) (h : bs.length ≠ f.size) :
    f.get bs = none := by
  cases he : f.get bs with
  | none => rfl
  | some a =>
    rw [← (f.canonical bs a).mp he] at h
    exact absurd (f.length a) h

def equiv (f : Field B) (e : A ≃ B) : Field A where
  size := f.size
  put a := f.put (e a)
  get bs := (f.get bs).map e.symm
  length a := f.length _
  canonical bs a := by
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨b,hb,he⟩
      subst a
      rw [e.apply_symm_apply]
      exact (f.canonical _ _).mp hb
    · intro h
      exact ⟨e a,(f.canonical _ _).mpr h,e.symm_apply_apply _⟩

def pair (f : Field A) (g : Field B) : Field (A × B) where
  size := f.size + g.size
  put t := f.put t.1 ++ g.put t.2
  get bs := (f.get (bs.take f.size)).bind fun a => (g.get (bs.drop f.size)).map (a,·)
  length t := by rw [List.length_append,f.length,g.length]
  canonical bs t := by
    obtain ⟨a,b⟩ := t
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨y,hy,he⟩ := Option.map_eq_some_iff.mp h
      cases he
      rw [(f.canonical _ _).mp hx,(g.canonical _ _).mp hy,List.take_append_drop]
    · intro h
      subst bs
      rw [List.take_left' (f.length a)]
      exact ⟨a,f.roundtrip _,by rw [List.drop_left' (f.length a),g.roundtrip]; rfl⟩

def octets (n : ℕ) : Field (Octets n) where
  size := n
  put := List.ofFn
  get bs := if h : bs.length = n then some (fun i => bs.get (Fin.cast h.symm i)) else none
  length _ := List.length_ofFn
  canonical bs a := by
    constructor
    · split
      · rename_i h
        intro he
        subst n
        rw [← Option.some.inj he]
        exact List.ofFn_get bs
      · simp
    · intro h
      subst bs
      rw [dite_eq_left List.length_ofFn]
      exact congrArg some (funext fun i => (List.get_ofFn a _).trans rfl)

def word (n : ℕ) : Field (Bits (8*n)) := (octets n).equiv (Bytes.big n).symm

theorem word_put (n : ℕ) (x : Bits (8*n)) : (word n).put x = Bytes.pack n x := rfl

def width (b : ℕ) := (b + 7) / 8

theorem enough (b : ℕ) : b ≤ 8 * width b := by unfold width; omega

def padded (b : ℕ) : Field (Bits b) where
  size := width b
  put x := (word (width b)).put ((Bytes.split (enough b)).symm (x,0))
  get bs := ((word (width b)).get bs).bind fun a =>
    let t := Bytes.split (enough b) a
    if t.2 = 0 then some t.1 else none
  length _ := (word _).length _
  canonical bs x := by
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨a,ha,hs⟩
      dsimp only at hs
      split at hs
      · rename_i h
        have ht : (x,0) = Bytes.split (enough b) a :=
          Prod.ext (Option.some.inj hs).symm h.symm
        rw [ht,Equiv.symm_apply_apply]
        exact ((word _).canonical _ _).mp ha
      · contradiction
    · intro h
      refine ⟨_,((word _).canonical _ _).mpr h,?_⟩
      simp

theorem padded_parse (b : ℕ) (x : Bits b) (y : Bits (8 * width b - b)) :
    (padded b).get (Bytes.pack (width b) ((Bytes.split (enough b)).symm (x,y))) =
      if y = 0 then some x else none := by
  rw [← word_put]
  simp only [padded,roundtrip,Option.bind_some,Equiv.apply_symm_apply]

theorem padded_value (b : ℕ) (x : Bits b) :
    ((Bytes.split (enough b)).symm (x,0)).val = 2^(8 * width b - b) * x.val := by
  change (finProdFinEquiv (x,(0 : Bits (8 * width b - b)))).val = _
  rw [finProdFinEquiv_apply_val,Fin.val_zero,zero_add]

end Field
end Graft.Wire
end
