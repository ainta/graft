module
public import Graft.LocalRow
public import Graft.LocalTables

@[expose] public section

/-!
# Checking 120 moment entries at once

Expand (1 + a X + z X^37 + b X^45)^8. Choosing j non-unit factors,
including v from a and w from z, gives exactly the desired multinomial
times (8 choose j). The exponents are distinct on the entire simplex
v+w+u ≤ 8. Evaluation at X = 2^160 therefore gives all entries in a
single integer, once the no-carry bound has been established.
-/

namespace Graft.Local.Pack
set_option maxHeartbeats 1000000

theorem encode_inj (v w u x y z : ℕ) (ha : v+w+u ≤ 8) (hb : x+y+z ≤ 8)
    (he : v+37*w+45*u = x+37*y+45*z) : v=x ∧ w=y ∧ u=z := by
  have aux (a b : ℤ) (ha : -8 ≤ a) (ha' : a ≤ 8) (hb : -8 ≤ b) (hb' : b ≤ 8)
      (h1 : -8 ≤ 37*b+45*a ∧ 37*b+45*a ≤ 8)
      (h2 : -8 ≤ 37*b+44*a ∧ 37*b+44*a ≤ 8)
      (h3 : -8 ≤ 36*b+45*a ∧ 36*b+45*a ≤ 8)
      (h4 : -8 ≤ 36*b+44*a ∧ 36*b+44*a ≤ 8) : a=0 ∧ b=0 := by
    interval_cases a <;> omega
  set a : ℤ := (u:ℤ)-z with haa
  set b : ℤ := (w:ℤ)-y with hbb
  have he' : (v:ℤ) - x + 37*b + 45*a = 0 := by omega
  have l : -8 ≤ a := by omega
  have h : a ≤ 8 := by omega
  have := aux a b l h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

def index (j v w : ℕ) := v + 37*w + 45*(j-v-w)

abbrev Ix := (j : Fin 9) × (v : Fin (j.val+1)) × Fin (j.val-v.val+1)

def degree (i : Ix) := index i.1.val i.2.1.val i.2.2.val

theorem degree_inj : Function.Injective degree := by
  rintro ⟨⟨j,hj⟩,⟨v,hv⟩,⟨w,hw⟩⟩ ⟨⟨k,hk⟩,⟨x,hx⟩,⟨y,hy⟩⟩ h
  change index j v w = index k x y at h
  change v < j+1 at hv
  change w < j-v+1 at hw
  change x < k+1 at hx
  change y < k-x+1 at hy
  obtain ⟨he1,he2,he3⟩ := encode_inj v w (j-v-w) x y (k-x-y) (by omega) (by omega) h
  obtain rfl : j = k := by omega
  subst x y
  rfl

def entry (a z b j v w : ℕ) :=
  Nat.choose 8 j * multiplicity j v w * ways a z b j v w

def coefficient (a z b : ℕ) (i : Ix) := entry a z b i.1.val i.2.1.val i.2.2.val

def value (a z b X : ℕ) := (a * X + (z * X^37 + b * X^45) + 1)^8

theorem binomial (a b n : ℕ) :
    (a+b)^n = ∑ i : Fin (n+1), a^i.val * b^(n-i.val) * n.choose i.val := by
  rw [add_pow,Fin.sum_univ_eq_sum_range (fun k => a^k*b^(n-k)*n.choose k)]
  simp only [Nat.cast_id]

theorem expand (a z b X : ℕ) :
    value a z b X = ∑ i : Ix, coefficient a z b i * X^degree i := by
  simp only [value,binomial,one_pow,mul_one,Finset.sum_mul,Finset.mul_sum,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => ?_
  simp only [coefficient,entry,multiplicity,ways,degree,index,mul_pow,pow_add,pow_mul]
  ring

end Graft.Local.Pack
end
