module

public import Mathlib

@[expose] public section

noncomputable section
open Finset Real

namespace Selberg.FixedPoint

structure LogWeight (C r : ℝ) (w : ArithmeticFunction ℝ) : Prop where
  mult : w.IsMultiplicative
  nonneg : ∀ n, 0 ≤ w n
  support : ∀ n, w n ≠ 0 → Squarefree n ∧ ∀ p ∈ n.primeFactors, 2 * C ^ (1 / r) ≤ log p
  prime : ∀ p, p.Prime → w p ≤ C * log p ^ (-r)

end Selberg.FixedPoint
