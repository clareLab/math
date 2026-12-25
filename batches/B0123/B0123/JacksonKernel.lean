module

public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section

namespace B0123

open Complex Set MeasureTheory intervalIntegral Filter Topology
open scoped FourierTransform Convolution Real

def triangle (x : ℝ) : ℝ := max 0 (1 - |x|)

theorem triangle_nonneg (x : ℝ) : 0 ≤ triangle x := le_max_left _ _

theorem triangle_eq_zero {x : ℝ} (h : 1 ≤ |x|) : triangle x = 0 :=
  max_eq_left (by linarith)

theorem triangle_of_abs_le {x : ℝ} (h : |x| ≤ 1) : triangle x = 1 - |x| :=
  max_eq_right (by linarith)

theorem triangle_neg (x : ℝ) : triangle (-x) = triangle x := by
  simp [triangle]

theorem continuous_triangle : Continuous triangle :=
  continuous_const.max (continuous_const.sub continuous_abs)

theorem hasCompactSupport_triangle : HasCompactSupport fun x => (triangle x : ℂ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun x hx => ?_
  have : 1 ≤ |x| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  simp [triangle_eq_zero this]

theorem integrable_triangle : Integrable fun x => (triangle x : ℂ) :=
  (continuous_ofReal.comp continuous_triangle).integrable_of_hasCompactSupport
    hasCompactSupport_triangle

theorem integral_eq_intervalIntegral_of_triangle {f : ℝ → ℂ}
    (hf : ∀ x, 1 ≤ |x| → f x = 0) : ∫ x, f x = ∫ x in (-1 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf x ?_).symm
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with hx | hx
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

theorem intervalIntegral_symm {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ x in (-1 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, (f (-x) + f x) := by
  rw [← integral_add_adjacent_intervals (b := 0) (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), intervalIntegral.integral_add (f := fun x => f (-x)) (g := f)
    ((hf.comp continuous_neg).intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  congr 1
  simp

theorem integral_cos_mul_one_sub {a : ℝ} (ha : a ≠ 0) :
    ∫ v in (0 : ℝ)..1, 2 * (1 - v) * Real.cos (a * v) = 2 * (1 - Real.cos a) / a ^ 2 := by
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun v => 2 * ((1 - v) * Real.sin (a * v) / a - Real.cos (a * v) / a ^ 2))
      (2 * (1 - v) * Real.cos (a * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun v => a * v) a v := by
      simpa using (hasDerivAt_id v).const_mul a
    have h2 := (((hasDerivAt_id v).const_sub 1).mul h1.sin).div_const a
    have h3 := h1.cos.div_const (a ^ 2)
    have h4 := (h2.sub h3).const_mul 2
    convert h4 using 1
    · funext x
      simp only [Pi.sub_apply, Pi.mul_apply, id]
    · simp only [id]
      field_simp
      ring
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [sub_self, zero_mul, mul_zero, Real.sin_zero, Real.cos_zero, mul_one]
  field_simp
  ring

theorem fourier_triangle (w : ℝ) :
    𝓕 (fun x => (triangle x : ℂ)) w = ((Real.sinc (π * w) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hc : Continuous fun v : ℝ => cexp (↑(-2 * π * v * w) * I) • (triangle v : ℂ) := by
    have := continuous_triangle
    fun_prop
  rw [integral_eq_intervalIntegral_of_triangle (fun x hx => by simp [triangle_eq_zero hx]),
    intervalIntegral_symm hc]
  have hpt : ∀ v ∈ uIcc (0 : ℝ) 1,
      cexp (↑(-2 * π * -v * w) * I) • (triangle (-v) : ℂ) +
        cexp (↑(-2 * π * v * w) * I) • (triangle v : ℂ) =
      ((2 * (1 - v) * Real.cos (2 * π * w * v) : ℝ) : ℂ) := by
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    rw [triangle_neg, triangle_of_abs_le (by rw [abs_of_nonneg hv.1]; exact hv.2),
      abs_of_nonneg hv.1, smul_eq_mul, smul_eq_mul, ← add_mul]
    push_cast
    have h2 := Complex.two_cos (↑(2 * π * w * v))
    push_cast at h2
    rw [show (2 : ℂ) * (1 - ↑v) * Complex.cos (2 * ↑π * ↑w * ↑v) =
      (2 * Complex.cos (2 * ↑π * ↑w * ↑v)) * (1 - ↑v) by ring, h2]
    congr 3 <;> ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal]
  congr 1
  by_cases hw : w = 0
  · subst hw
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, Real.sinc_zero, one_pow]
    have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v => 2 * v - v ^ 2) (2 * (1 - v)) v := by
      intro v _
      have := ((hasDerivAt_id v).const_mul 2).sub (hasDerivAt_pow 2 v)
      convert this using 1
      · funext x
        simp only [Pi.sub_apply, id]
      · norm_num
        ring
    rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  · have ha : 2 * π * w ≠ 0 := by positivity
    rw [integral_cos_mul_one_sub ha, Real.sinc_of_ne_zero (by positivity)]
    have hc2 : Real.cos (2 * π * w) = 1 - 2 * Real.sin (π * w) ^ 2 := by
      rw [show 2 * π * w = 2 * (π * w) by ring, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (π * w)]
    rw [hc2]
    field_simp
    ring

def triangleConvolution : ℝ → ℂ :=
  (fun x => (triangle x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] fun x => (triangle x : ℂ)

theorem continuous_triangleConvolution : Continuous triangleConvolution :=
  hasCompactSupport_triangle.continuous_convolution_left _
    (continuous_ofReal.comp continuous_triangle) integrable_triangle.locallyIntegrable

theorem integrable_triangleConvolution : Integrable triangleConvolution :=
  integrable_triangle.integrable_convolution _ integrable_triangle

theorem fourier_triangleConvolution (w : ℝ) :
    𝓕 triangleConvolution w = ((Real.sinc (π * w) ^ 4 : ℝ) : ℂ) := by
  rw [triangleConvolution, Real.fourier_mul_convolution_eq integrable_triangle
    integrable_triangle, fourier_triangle]
  push_cast
  ring

theorem sinc_pow_four_le (x : ℝ) : Real.sinc x ^ 4 ≤ 4 / (1 + x ^ 2) ^ 2 := by
  have h4 : Real.sinc x ^ 4 = |Real.sinc x| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ _).symm
  rw [h4]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  by_cases hx : |x| ≤ 1
  · have h1 : |Real.sinc x| ^ 4 ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one x)
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity), one_mul]
    have : x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    nlinarith
  · rw [not_le] at hx
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, abs_zero] at hx
      linarith
    have hs : |Real.sinc x| ≤ |x|⁻¹ := by
      rw [Real.sinc_of_ne_zero hx0, abs_div, div_le_iff₀ (abs_pos.mpr hx0),
        inv_mul_cancel₀ (abs_ne_zero.mpr hx0)]
      exact Real.abs_sin_le_one x
    have hs4 : |Real.sinc x| ^ 4 ≤ (|x|⁻¹) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hs 4
    refine hs4.trans ?_
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hx2 : 1 ≤ x ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have : |x| ^ 4 = (x ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    rw [this]
    nlinarith

theorem integrable_majorant (c : ℝ) (hc : c ≠ 0) :
    Integrable fun x : ℝ => 4 / (1 + (c * x) ^ 2) ^ 2 := by
  have h1 : Integrable fun x : ℝ => 4 * (1 + (c * x) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' hc).const_mul 4
  refine h1.mono' (continuous_const.div (by fun_prop) fun x => by positivity).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hp : 1 ≤ 1 + (c * x) ^ 2 := by nlinarith [sq_nonneg (c * x)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
  gcongr
  nlinarith

theorem integrable_fourier_triangleConvolution : Integrable (𝓕 triangleConvolution) := by
  simp_rw [funext fourier_triangleConvolution]
  refine Integrable.ofReal ((integrable_majorant π Real.pi_ne_zero).mono' ?_ ?_)
  · exact (by fun_prop : Continuous fun w : ℝ => Real.sinc (π * w) ^ 4).aestronglyMeasurable
  · refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg ⟨2, rfl⟩ _)]
    exact sinc_pow_four_le _

theorem triangleConvolution_eq_integral (v : ℝ) :
    triangleConvolution v =
      ∫ w : ℝ, cexp (↑(2 * π * w * v) * I) * ((Real.sinc (π * w) ^ 4 : ℝ) : ℂ) := by
  have h := integrable_triangleConvolution.fourierInv_fourier_eq
    integrable_fourier_triangleConvolution continuous_triangleConvolution.continuousAt (v := v)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [smul_eq_mul, fourier_triangleConvolution]
  congr 1
  congr 2
  push_cast
  ring

def jacksonKernel (y : ℝ) : ℝ := 3 / (8 * π) * Real.sinc (y / 4) ^ 4

def jacksonTransform (ξ : ℝ) : ℂ := 3 / 2 * triangleConvolution (2 * ξ)

theorem jacksonKernel_nonneg (y : ℝ) : 0 ≤ jacksonKernel y :=
  mul_nonneg (by positivity) (Even.pow_nonneg ⟨2, rfl⟩ _)

theorem continuous_jacksonKernel : Continuous jacksonKernel := by
  unfold jacksonKernel
  have := Real.continuous_sinc
  fun_prop

theorem jacksonKernel_le (y : ℝ) : jacksonKernel y ≤ 3 / (2 * π) / (1 + (y / 4) ^ 2) ^ 2 := by
  unfold jacksonKernel
  calc 3 / (8 * π) * Real.sinc (y / 4) ^ 4 ≤ 3 / (8 * π) * (4 / (1 + (y / 4) ^ 2) ^ 2) := by
        gcongr
        exact sinc_pow_four_le _
    _ = 3 / (2 * π) / (1 + (y / 4) ^ 2) ^ 2 := by
        field_simp
        ring

theorem integrable_jacksonKernel : Integrable jacksonKernel := by
  refine ((integrable_majorant (1 / 4) (by norm_num)).const_mul (3 / (8 * π))).mono'
    continuous_jacksonKernel.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (jacksonKernel_nonneg y)]
  refine (jacksonKernel_le y).trans_eq ?_
  field_simp
  ring

theorem integral_jacksonKernel_mul_exp (ξ : ℝ) :
    ∫ y : ℝ, (jacksonKernel y : ℂ) * cexp (↑(y * ξ) * I) = jacksonTransform ξ := by
  rw [jacksonTransform, triangleConvolution_eq_integral]
  have hsub := Measure.integral_comp_mul_left
    (fun y : ℝ => (jacksonKernel y : ℂ) * cexp (↑(y * ξ) * I)) (4 * π)
  have h4 : (4 * π : ℝ) ≠ 0 := by positivity
  rw [abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)] at hsub
  have hint : ∫ y : ℝ, (jacksonKernel y : ℂ) * cexp (↑(y * ξ) * I) =
      (4 * π : ℝ) • ∫ w : ℝ, (jacksonKernel (4 * π * w) : ℂ) * cexp (↑(4 * π * w * ξ) * I) := by
    rw [hsub, smul_smul, mul_inv_cancel₀ h4, one_smul]
  rw [hint, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have he : cexp (↑(4 * π * w * ξ) * I) = cexp (↑(2 * π * w * (2 * ξ)) * I) := by
    congr 2
    push_cast
    ring
  simp only [jacksonKernel, Complex.real_smul]
  rw [he, show 4 * π * w / 4 = π * w by ring]
  push_cast
  field_simp
  ring

theorem norm_jacksonTransform_le (ξ : ℝ) (h : ∫ y, jacksonKernel y = 1) :
    ‖jacksonTransform ξ‖ ≤ 1 := by
  rw [← integral_jacksonKernel_mul_exp, ← h]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (jacksonKernel_nonneg y)]

theorem triangleConvolution_zero : triangleConvolution 0 = 2 / 3 := by
  rw [triangleConvolution, convolution_def]
  simp only [ContinuousLinearMap.mul_apply', zero_sub, triangle_neg]
  have hc : Continuous fun t : ℝ => (triangle t : ℂ) * (triangle t : ℂ) := by
    have := continuous_triangle
    fun_prop
  rw [integral_eq_intervalIntegral_of_triangle (fun x hx => by simp [triangle_eq_zero hx]),
    intervalIntegral_symm hc]
  have hpt : ∀ v ∈ uIcc (0 : ℝ) 1,
      (triangle (-v) : ℂ) * (triangle (-v) : ℂ) + (triangle v : ℂ) * (triangle v : ℂ) =
      ((2 * (1 - v) ^ 2 : ℝ) : ℂ) := by
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    rw [triangle_neg, triangle_of_abs_le (by rw [abs_of_nonneg hv.1]; exact hv.2),
      abs_of_nonneg hv.1]
    push_cast
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal]
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v => -(2 / 3) * (1 - v) ^ 3)
      (2 * (1 - v) ^ 2) v := by
    intro v _
    have := (((hasDerivAt_id v).const_sub 1).pow 3).const_mul (-(2 / 3 : ℝ))
    convert this using 1
    · funext x
      simp only [Pi.pow_apply, id]
    · simp only [id]
      push_cast
      ring
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  push_cast
  norm_num

theorem integral_jacksonKernel : ∫ y, jacksonKernel y = 1 := by
  have h := integral_jacksonKernel_mul_exp 0
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    jacksonTransform, triangleConvolution_zero] at h
  rw [integral_complex_ofReal] at h
  have : ((∫ y, jacksonKernel y : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [h]
    norm_num
  exact_mod_cast this

theorem jacksonTransform_eq_zero {ξ : ℝ} (h : 1 ≤ |ξ|) : jacksonTransform ξ = 0 := by
  rw [jacksonTransform, mul_eq_zero]
  right
  apply Function.notMem_support.mp
  intro hs
  have hs' := (support_convolution_subset (L := ContinuousLinearMap.mul ℂ ℂ)) hs
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hs'
  have ha1 : |a| < 1 := by
    by_contra hc
    exact ha (by simp [triangle_eq_zero (not_lt.mp hc)])
  have hb1 : |b| < 1 := by
    by_contra hc
    exact hb (by simp [triangle_eq_zero (not_lt.mp hc)])
  have : |2 * ξ| < 2 := by
    rw [← hab]
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ < 2 := by linarith
  rw [abs_mul, abs_two] at this
  linarith

theorem integral_abs_div_one_add_sq_sq : ∫ u : ℝ, |u| / (1 + u ^ 2) ^ 2 = 1 := by
  have h := integral_comp_abs (f := fun u : ℝ => u / (1 + u ^ 2) ^ 2)
  simp only [sq_abs] at h
  rw [h]
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun u : ℝ => -(1 / 2) * (1 + u ^ 2)⁻¹)
      (x / (1 + x ^ 2) ^ 2) x := by
    intro x _
    have hp : (1 + x ^ 2) ≠ 0 := by positivity
    have := (HasDerivAt.inv ((hasDerivAt_pow 2 x).const_add 1) hp).const_mul (-(1 / 2 : ℝ))
    convert this using 1
    field_simp
    norm_num
    ring
  have hcont : ContinuousWithinAt (fun u : ℝ => -(1 / 2) * (1 + u ^ 2)⁻¹) (Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    have : ∀ u : ℝ, 1 + u ^ 2 ≠ 0 := fun u => by positivity
    fun_prop (disch := exact this _)
  have hlim : Tendsto (fun u : ℝ => -(1 / 2) * (1 + u ^ 2)⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun u : ℝ => (1 + u ^ 2)⁻¹) atTop (𝓝 0) := by
      apply Tendsto.inv_tendsto_atTop
      exact tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    simpa using this.const_mul (-(1 / 2 : ℝ))
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hd
    (fun x hx => by have : (0 : ℝ) < x := hx; positivity) hlim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hint hlim]
  norm_num

theorem integrable_abs_mul_jacksonKernel : Integrable fun y => |y| * jacksonKernel y := by
  have hm : Integrable fun u : ℝ => |u| / (1 + u ^ 2) ^ 2 := by
    by_contra hn
    have := integral_undef hn
    rw [integral_abs_div_one_add_sq_sq] at this
    exact one_ne_zero this
  have hm' : Integrable fun y : ℝ => 4 * (3 / (2 * π)) * (|y / 4| / (1 + (y / 4) ^ 2) ^ 2) := by
    have := hm.comp_div (show (4 : ℝ) ≠ 0 by norm_num)
    exact this.const_mul _
  refine hm'.mono' (by have := continuous_jacksonKernel; fun_prop)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (jacksonKernel_nonneg y))]
  calc |y| * jacksonKernel y ≤ |y| * (3 / (2 * π) / (1 + (y / 4) ^ 2) ^ 2) := by
        gcongr
        exact jacksonKernel_le y
    _ = 4 * (3 / (2 * π)) * (|y / 4| / (1 + (y / 4) ^ 2) ^ 2) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        field_simp

theorem integral_abs_mul_jacksonKernel_le : ∫ y, |y| * jacksonKernel y ≤ 24 / π := by
  have hm : Integrable fun u : ℝ => |u| / (1 + u ^ 2) ^ 2 := by
    by_contra hn
    have := integral_undef hn
    rw [integral_abs_div_one_add_sq_sq] at this
    exact one_ne_zero this
  have hm' : Integrable fun y : ℝ => 4 * (3 / (2 * π)) * (|y / 4| / (1 + (y / 4) ^ 2) ^ 2) := by
    have := hm.comp_div (show (4 : ℝ) ≠ 0 by norm_num)
    exact this.const_mul _
  have hval : ∫ y : ℝ, 4 * (3 / (2 * π)) * (|y / 4| / (1 + (y / 4) ^ 2) ^ 2) = 24 / π := by
    rw [MeasureTheory.integral_const_mul,
      Measure.integral_comp_div (fun u : ℝ => |u| / (1 + u ^ 2) ^ 2) 4,
      integral_abs_div_one_add_sq_sq]
    field_simp
    norm_num
  rw [← hval]
  refine integral_mono integrable_abs_mul_jacksonKernel hm' fun y => ?_
  calc |y| * jacksonKernel y ≤ |y| * (3 / (2 * π) / (1 + (y / 4) ^ 2) ^ 2) := by
        gcongr
        exact jacksonKernel_le y
    _ = 4 * (3 / (2 * π)) * (|y / 4| / (1 + (y / 4) ^ 2) ^ 2) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        field_simp

theorem integrable_sq_mul_jacksonKernel : Integrable fun y => y ^ 2 * jacksonKernel y := by
  have h1 : Integrable fun y : ℝ => 16 * (3 / (2 * π)) * (1 + ((1 / 4) * y) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (1 / 4 : ℝ) ≠ 0)).const_mul _
  refine h1.mono' (by have := continuous_jacksonKernel; fun_prop)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (jacksonKernel_nonneg y))]
  have hp : 0 < 1 + (y / 4) ^ 2 := by positivity
  calc y ^ 2 * jacksonKernel y ≤ y ^ 2 * (3 / (2 * π) / (1 + (y / 4) ^ 2) ^ 2) := by
        gcongr
        exact jacksonKernel_le y
    _ ≤ 16 * (1 + (y / 4) ^ 2) * (3 / (2 * π) / (1 + (y / 4) ^ 2) ^ 2) := by
        gcongr
        nlinarith
    _ = 16 * (3 / (2 * π)) * (1 + ((1 / 4) * y) ^ 2)⁻¹ := by
        rw [show (1 / 4) * y = y / 4 by ring]
        field_simp

end B0123
