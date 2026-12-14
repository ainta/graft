module
public import Graft.LocalSpec
public import Graft.Count

@[expose] public section

/-!
# Integer interface for the local moment tables

Each numerator includes the binomial factors assigning the visits.
The denominator counts j independent slot/word choices and k target
words. The same convention applies to every row of the table.
-/

namespace Graft.Local

def n (p : Profile) : ℕ := wordCount p.cap p.e (2^24)

def den (p : Profile) (k j : ℕ) : ℕ := (2^p.L * n p)^j * (n p)^k

noncomputable def tableFrom (p : Profile) (one : ℕ → ℕ → ℕ)
    (pair : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : PathMean.LocalTable where
  one j v := (one j v : ℝ) / den p 1 j
  pair k d j v w := (pair k d j v w : ℝ) / den p k j

end Graft.Local
end
