module

public import B0121.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real GaussianFourier
open scoped RealInnerProductSpace ENNReal NNReal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def stdGaussianDensity (x : V) : ℝ :=
  (2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

theorem stdGaussianDensity_nonneg (x : V) : 0 ≤ stdGaussianDensity x := by
  unfold stdGaussianDensity
  positivity

theorem continuous_stdGaussianDensity : Continuous (stdGaussianDensity (V := V)) := by
  unfold stdGaussianDensity
  fun_prop

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem integral_stdGaussianDensity : ∫ x : V, stdGaussianDensity x = 1 := by
  unfold stdGaussianDensity
  rw [integral_const_mul]
  have e : ∀ x : V, Real.exp (-‖x‖ ^ 2 / 2) = Real.exp (-(1 / 2) * ‖x‖ ^ 2) := fun x ↦ by
    congr 1
    ring
  simp_rw [e]
  rw [integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 2),
    show π / (1 / 2) = 2 * π by ring, ← Real.rpow_add (by positivity),
    show -(Module.finrank ℝ V : ℝ) / 2 + (Module.finrank ℝ V : ℝ) / 2 = 0 by ring,
    Real.rpow_zero]

theorem charFun_withDensity_stdGaussianDensity (t : V) :
    charFun (volume.withDensity fun x : V ↦ ENNReal.ofReal (stdGaussianDensity x)) t =
      Complex.exp (-(‖t‖ : ℂ) ^ 2 / 2) := by
  have hm : Measurable fun x : V ↦ ENNReal.ofReal (stdGaussianDensity x) :=
    ENNReal.measurable_ofReal.comp continuous_stdGaussianDensity.measurable
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have key : ∀ x : V, (ENNReal.ofReal (stdGaussianDensity x)).toReal •
      Complex.exp (⟪x, t⟫ * Complex.I) =
      (((2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((1 / 2 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * (⟪t, x⟫ : ℂ)) := by
    intro x
    rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg x), Complex.real_smul,
      stdGaussianDensity, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add,
      real_inner_comm]
    congr 2
    push_cast
    ring
  simp_rw [key]
  rw [integral_const_mul, integral_cexp_neg_mul_sq_norm_add
    (by rw [Complex.ofReal_re]; norm_num) Complex.I t]
  have e1 : (π : ℂ) / ((1 / 2 : ℝ) : ℂ) = ((2 * π : ℝ) : ℂ) := by
    push_cast
    ring
  have e2 : ((Module.finrank ℝ V : ℂ) / 2) = (((Module.finrank ℝ V : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e1, e2, ← Complex.ofReal_cpow (by positivity), ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity),
    show -(Module.finrank ℝ V : ℝ) / 2 + (Module.finrank ℝ V : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, Complex.ofReal_one, one_mul]
  congr 1
  rw [Complex.I_sq]
  push_cast
  ring

theorem stdGaussian_eq_withDensity :
    stdGaussian V = volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianDensity x) := by
  have hint : Integrable (fun x : V ↦ stdGaussianDensity x) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_stdGaussianDensity]
    exact one_ne_zero
  have : IsFiniteMeasure (volume.withDensity fun x : V ↦ ENNReal.ofReal (stdGaussianDensity x)) :=
    isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_stdGaussian, charFun_withDensity_stdGaussianDensity]

omit [FiniteDimensional ℝ V] in
theorem measurable_ofReal_stdGaussianDensity :
    Measurable fun x : V ↦ ENNReal.ofReal (stdGaussianDensity x) :=
  ENNReal.measurable_ofReal.comp continuous_stdGaussianDensity.measurable

theorem gaussianPDF_zero_one (ζ : ℝ) :
    gaussianPDF 0 1 ζ = ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-ζ ^ 2 / 2)) := by
  simp [gaussianPDF, gaussianPDFReal]

theorem lintegral_stdGaussian_prod {F : V × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂(stdGaussian V).prod (gaussianReal 0 1) =
      ∫⁻ u, ∫⁻ ζ, ENNReal.ofReal (stdGaussianDensity u) * gaussianPDF 0 1 ζ * F (u, ζ) := by
  have hd : Measurable fun z : V × ℝ ↦
      ENNReal.ofReal (stdGaussianDensity z.1) * gaussianPDF 0 1 z.2 :=
    (measurable_ofReal_stdGaussianDensity.comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  rw [stdGaussian_eq_withDensity, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity measurable_ofReal_stdGaussianDensity (measurable_gaussianPDF 0 1),
    lintegral_withDensity_eq_lintegral_mul _ hd hF, lintegral_prod _ (hd.mul hF).aemeasurable]
  rfl

theorem lintegral_stdGaussian {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂stdGaussian V = ∫⁻ u, ENNReal.ofReal (stdGaussianDensity u) * f u := by
  rw [stdGaussian_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ measurable_ofReal_stdGaussianDensity hf]
  rfl

end B0121
