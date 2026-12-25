module

public import B0121.Increment.GaussianDensity
public import B0121.Increment.Ray
public import B0121.Increment.HalfPlane

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

noncomputable def angleIntegral (d : ℕ) (z c : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..π, max (z * cos t + c * sin t) 0 * sin t ^ (d - 1)

noncomputable def directionConstant (d : ℕ) : ℝ :=
  (2 * π) ^ (-(d : ℝ) / 2) * (√(2 * π))⁻¹ * radialGammaIntegral d

theorem directionConstant_nonneg (d : ℕ) : 0 ≤ directionConstant d :=
  mul_nonneg (by positivity) (radialGammaIntegral_pos d).le

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def incrementDensity (z : ℝ) (a : V) (h : V → ℝ) (u : V) : ℝ≥0∞ :=
  ∫⁻ ζ, ENNReal.ofReal (stdGaussianDensity u) * gaussianPDF 0 1 ζ *
    ENNReal.ofReal (max (z * ζ + ⟪a, u⟫ - h u) 0)

omit [FiniteDimensional ℝ V] in
theorem measurable_incrementDensity (z : ℝ) (a : V) {h : V → ℝ} (hh : Continuous h) :
    Measurable (incrementDensity z a h) := by
  have hc : Continuous fun q : V × ℝ ↦ max (z * q.2 + ⟪a, q.1⟫ - h q.1) 0 :=
    (((continuous_const.mul continuous_snd).add (continuous_const.inner continuous_fst)).sub
      (hh.comp continuous_fst)).max continuous_const
  have hm : Measurable fun q : V × ℝ ↦ ENNReal.ofReal (stdGaussianDensity q.1) *
      gaussianPDF 0 1 q.2 * ENNReal.ofReal (max (z * q.2 + ⟪a, q.1⟫ - h q.1) 0) :=
    ((measurable_ofReal_stdGaussianDensity.comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp hc.measurable)
  exact hm.lintegral_prod_right'

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem rayIntegral_incrementDensity (hd : 1 ≤ Module.finrank ℝ V) (z : ℝ) (a : V)
    {h : V → ℝ} (hhom : ∀ ρ : ℝ, 0 < ρ → ∀ v, h (ρ • v) = ρ * h v) {e : V} (he : ‖e‖ = 1) :
    rayIntegral (incrementDensity z a h) e =
      ENNReal.ofReal (directionConstant (Module.finrank ℝ V)) *
        ENNReal.ofReal (angleIntegral (Module.finrank ℝ V) z (⟪a, e⟫ - h e)) := by
  set d := Module.finrank ℝ V
  set c := ⟪a, e⟫ - h e with hc
  have hK : 0 ≤ (2 * π) ^ (-(d : ℝ) / 2) * (√(2 * π))⁻¹ := by positivity
  have key : ∀ ρ ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (ρ ^ (d - 1)) * incrementDensity z a h (ρ • e) =
        ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * (√(2 * π))⁻¹) *
          ∫⁻ ζ, ENNReal.ofReal (ρ ^ (d - 1) * max (z * ζ + ρ * c) 0 *
            Real.exp (-(ρ ^ 2 + ζ ^ 2) / 2)) := by
    intro ρ hρ
    have hρ' : (0 : ℝ) < ρ := hρ
    rw [incrementDensity, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ζ ↦ ?_
    have h1 : 0 ≤ stdGaussianDensity (ρ • e) := stdGaussianDensity_nonneg _
    have h2 : 0 ≤ (√(2 * π))⁻¹ * Real.exp (-ζ ^ 2 / 2) := by positivity
    have h3 : 0 ≤ ρ ^ (d - 1) := by positivity
    rw [gaussianPDF_zero_one, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2),
      ← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_mul hK]
    congr 1
    have hn : ‖ρ • e‖ = ρ := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hρ']
    have hx : z * ζ + ⟪a, ρ • e⟫ - h (ρ • e) = z * ζ + ρ * c := by
      rw [real_inner_smul_right, hhom ρ hρ' e, hc]
      ring
    have hexp : Real.exp (-ρ ^ 2 / 2) * Real.exp (-ζ ^ 2 / 2) =
        Real.exp (-(ρ ^ 2 + ζ ^ 2) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [stdGaussianDensity, hn, hx, ← hexp]
    ring
  rw [rayIntegral, setLIntegral_congr_fun measurableSet_Ioi key,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_halfPlane d hd z c, ← mul_assoc,
    ← ENNReal.ofReal_mul hK]
  rfl

omit [FiniteDimensional ℝ V] in
theorem rayIntegral_eq_of_ne_zero (hd : 1 ≤ Module.finrank ℝ V) {f : V → ℝ≥0∞}
    (hf : Measurable f) {u : V} (hu : u ≠ 0) :
    rayIntegral f u = ENNReal.ofReal (‖u‖ ^ Module.finrank ℝ V)⁻¹ *
      rayIntegral f (‖u‖⁻¹ • u) := by
  have hm : 0 < ‖u‖ := norm_pos_iff.2 hu
  conv_lhs => rw [← smul_inv_smul₀ hm.ne' u]
  exact rayIntegral_smul hd hf _ hm

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_inv_smul_self {u : V} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]

theorem lintegral_incrementDensity_le (hd : 1 ≤ Module.finrank ℝ V) (z : ℝ) (a : V)
    {h : V → ℝ} (hh : Continuous h) (hhom : ∀ ρ : ℝ, 0 < ρ → ∀ v, h (ρ • v) = ρ * h v)
    {g : V → ℝ≥0∞} (hg : Measurable g) (κ : ℝ)
    (hb : ∀ e : V, ‖e‖ = 1 → ENNReal.ofReal (angleIntegral (Module.finrank ℝ V) z (⟪a, e⟫ - h e)) ≤
      ENNReal.ofReal κ * rayIntegral g e) :
    ∫⁻ u, incrementDensity z a h u ≤
      ENNReal.ofReal (directionConstant (Module.finrank ℝ V)) * ENNReal.ofReal κ * ∫⁻ u, g u := by
  have hF := measurable_incrementDensity z a hh
  refine lintegral_le_mul_of_rayIntegral_le hd hF hg _ fun u hu ↦ ?_
  have he := norm_inv_smul_self hu
  rw [rayIntegral_eq_of_ne_zero hd hF hu,
    rayIntegral_eq_of_ne_zero hd hg hu, rayIntegral_incrementDensity hd z a hhom he]
  calc _ ≤ ENNReal.ofReal (‖u‖ ^ Module.finrank ℝ V)⁻¹ *
        (ENNReal.ofReal (directionConstant (Module.finrank ℝ V)) *
          (ENNReal.ofReal κ * rayIntegral g (‖u‖⁻¹ • u))) := by
        gcongr
        exact hb _ he
    _ = _ := by ring

theorem le_lintegral_incrementDensity (hd : 1 ≤ Module.finrank ℝ V) (z : ℝ) (a : V)
    {h : V → ℝ} (hh : Continuous h) (hhom : ∀ ρ : ℝ, 0 < ρ → ∀ v, h (ρ • v) = ρ * h v)
    {g : V → ℝ≥0∞} (hg : Measurable g) (κ : ℝ)
    (hb : ∀ e : V, ‖e‖ = 1 → ENNReal.ofReal κ * rayIntegral g e ≤
      ENNReal.ofReal (angleIntegral (Module.finrank ℝ V) z (⟪a, e⟫ - h e))) :
    ENNReal.ofReal (directionConstant (Module.finrank ℝ V)) * ENNReal.ofReal κ * ∫⁻ u, g u ≤
      ∫⁻ u, incrementDensity z a h u := by
  have hF := measurable_incrementDensity z a hh
  refine mul_le_lintegral_of_le_rayIntegral hd hF hg _ fun u hu ↦ ?_
  have he := norm_inv_smul_self hu
  rw [rayIntegral_eq_of_ne_zero hd hF hu,
    rayIntegral_eq_of_ne_zero hd hg hu, rayIntegral_incrementDensity hd z a hhom he]
  calc _ = ENNReal.ofReal (‖u‖ ^ Module.finrank ℝ V)⁻¹ *
        (ENNReal.ofReal (directionConstant (Module.finrank ℝ V)) *
          (ENNReal.ofReal κ * rayIntegral g (‖u‖⁻¹ • u))) := by ring
    _ ≤ _ := by
        gcongr
        exact hb _ he

end B0121
