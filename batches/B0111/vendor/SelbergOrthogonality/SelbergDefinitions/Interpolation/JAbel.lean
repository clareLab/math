module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Log

@[expose] public section

noncomputable section
open Finset Real

namespace Selberg.Interpolation

def ShortB (b : ℕ → ℂ) (Cb ε : ℝ) : Prop :=
  ∀ l s h : ℕ, 2 ^ l ≤ s → s + h ≤ 2 * 2 ^ l →
    ‖∑ n ∈ Ico s (s + h), b n‖ ≤ Cb * (((2 : ℝ) ^ l) ^ ε * √(h : ℝ))

end Selberg.Interpolation
