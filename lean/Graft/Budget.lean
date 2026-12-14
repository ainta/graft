module
public import Graft.Rank
public import Graft.Rate

@[expose] public section

/-!
# The random-oracle bound, with the verifier included

The setup term charges coincidences between distinct users. The query
term uses the expected prefix multiplicity and the expected maximum
covered fraction. The quota constrains the eventual target only.
-/

noncomputable section
namespace Graft
open ENNReal

def unitRate (b : ℕ) : ℝ≥0∞ := 1 / (2 : ℝ≥0∞)^b

def orderedPairs (n : ℕ) : ℝ≥0∞ := (n : ℝ≥0∞) * ((n-1 : ℕ) : ℝ≥0∞)

def prefixRate (n : ℕ) := 1 + orderedPairs n * unitRate 136

def pairRate (p : Profile) :=
  unitRate 256 + unitRate 136 *
    ((sites p : ℝ≥0∞) * unitRate p.bits +
      2^p.a * (1 / (Fintype.card (WotsWord p) : ℝ≥0∞)))

def setupRate (p : Profile) (n : ℕ) := orderedPairs n * pairRate p

def queryRate (p : Profile) (n r : ℕ) :=
  (n : ℝ≥0∞) * unitRate 256 + (n : ℝ≥0∞) * unitRate 192 +
    prefixRate n * (2 * unitRate p.bits + eta p) + tau p * maxCover p n r

def romBound (p : Profile) (n r q : ℕ) :=
  setupRate p n + (q : ℝ≥0∞) * queryRate p n r

end Graft
end
end
