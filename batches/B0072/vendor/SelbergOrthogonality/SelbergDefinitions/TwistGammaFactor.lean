module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

@[expose] public section

noncomputable section
open Finset Real
open scoped ComplexConjugate

namespace Selberg

def twistDiscreteWeight (d L : ℕ) (j : Fin (d / 2)) : ℕ :=
  2 * L + 2 * (j.val + 1) + d % 2

def twistDiscreteShift (d L : ℕ) (j : Fin (d / 2)) : ℝ :=
  ((twistDiscreteWeight d L j : ℝ) - 1) / 2

def twistGamma (d L e : ℕ) (s : ℂ) : ℂ :=
  Complex.Gammaℝ (s + e) ^ (d % 2) * ∏ j : Fin (d / 2),
    Complex.Gammaℂ (s + (twistDiscreteShift d L j : ℂ))

def twistOscillationShift (d L e : ℕ) : ℝ :=
  (∑ j : Fin (d/2), (twistDiscreteShift d L j - 1/2)) +
    ((d%2:ℕ):ℝ)*((e:ℝ)-1)/2

end Selberg
