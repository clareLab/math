module

public import SelbergDefinitions.FixedPoint.Squarefree

@[expose] public section

noncomputable section
open Finset Real

namespace Selberg.FixedPoint

def mloc (C C0 θ : ℝ) (L p k : ℕ) : ℝ :=
  if p < L then 0 else if k = 1 then C * log p ^ (-3 : ℝ)
    else (C * (1 + log p) ^ C0 * (p : ℝ) ^ θ) ^ k

def mstar (C C0 θ : ℝ) (L n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, mloc C C0 θ L p (n.factorization p)

variable {C C0 θ : ℝ} {L : ℕ}
end Selberg.FixedPoint
