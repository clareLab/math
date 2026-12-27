module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

open ArithmeticFunction MeasureTheory

namespace Selberg.ShortPrimes

def Delta (J : Set ℝ) : ℝ := (∑ᶠ n ∈ {n : ℕ | (n : ℝ) ∈ J}, Λ n) - volume.real J

end Selberg.ShortPrimes
