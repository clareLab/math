module

public import SelbergDefinitions.Statement.Basic
public import SelbergOrthogonality.TwistGammaFactor

@[expose] public section

noncomputable section

open Finset

namespace Selberg

theorem twistGammaFactor_eq (d L : ℕ) (χ : PrimChar) (s : ℂ) :
    twistGammaFactor d L χ s = twistGamma d L (twistE d χ) s := by
  unfold twistGammaFactor twistGamma
  congr 1
  rw [show Icc 1 (d / 2) = Ico 1 (d / 2 + 1) from rfl, prod_Ico_eq_prod_range,
    Nat.add_sub_cancel, ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl (fun j _ => ?_)
  congr 2
  unfold weightK twistDiscreteShift twistDiscreteWeight
  push_cast
  ring

end Selberg
