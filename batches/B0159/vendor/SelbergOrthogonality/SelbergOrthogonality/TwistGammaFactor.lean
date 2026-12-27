module

public import SelbergDefinitions.TwistGammaFactor
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

@[expose] public section

noncomputable section

open Finset Real
open scoped ComplexConjugate

namespace Selberg

theorem twistDiscreteShift_nonneg (d L : ℕ) (j : Fin (d / 2)) :
    0 ≤ twistDiscreteShift d L j := by
  have h : 1 ≤ twistDiscreteWeight d L j := by unfold twistDiscreteWeight; omega
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by norm_num)

theorem twistGamma_conj (d L e : ℕ) (s : ℂ) :
    twistGamma d L e (conj s) = conj (twistGamma d L e s) := by
  simp only [twistGamma, map_mul, map_pow, map_prod, ← Complex.Gammaℝ_conj, ← Complex.Gammaℂ_conj,
    map_add, map_natCast, Complex.conj_ofReal]

end Selberg
