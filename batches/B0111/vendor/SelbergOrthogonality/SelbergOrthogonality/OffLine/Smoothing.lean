module

public import SelbergOrthogonality.OscillationLeftSmoothing
public import SelbergOrthogonality.OscillationFactorSmoothing
public import SelbergOrthogonality.OscillationDirichletMoment
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

noncomputable section

open Finset MeasureTheory Real Set

namespace Selberg

theorem finiteOrder_shift {g : ℂ → ℂ} (hg : FiniteOrder g) (s : ℂ) :
    FiniteOrder (fun w => g (s+w)) := by
  obtain ⟨C,hC,j,hj⟩ := hg
  refine ⟨C*(1+‖s‖)^j, by positivity, j, fun w => (hj _).trans ?_⟩
  rw [exp_le_exp, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by
    linarith [norm_add_le s w, mul_nonneg (norm_nonneg s) (norm_nonneg w)]) _) hC.le

theorem Continuation.smoothed_shift {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) (ha : a 1 = 1)
    {σ y t u : ℝ} (hσ : σ ≠ 0) (hy : y < 0) (hy₁ : -1 ≤ y) (hσy : σ + y ≠ 1) :
    (∫ v : ℝ, (g (line σ t+line 1 v)/(line σ t-1)^m) *
      gaussianSmoothingKernel u (line 1 v) / line 1 v) =
      (∫ v : ℝ, (g (line σ t+line y v)/(line σ t-1)^m) *
        gaussianSmoothingKernel u (line y v) / line y v) +
      value m g (line σ t) *
        (gaussianSmoothingMass 0 1 - gaussianSmoothingMass 0 y) := by
  let s := line σ t
  let F (w : ℂ) := g (s+w)/(s-1)^m
  have hF : Differentiable ℂ F := (h.entire.comp (by fun_prop)).div_const _
  have hFo : FiniteOrder F := by
    unfold F
    simp_rw [div_eq_mul_inv]
    exact (finiteOrder_shift h.order s).mul (FiniteOrder.const _)
  have habs : |y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hs := smoothing_kernel_strip_shift hF hFo (gaussianSmoothingKernel_differentiable u)
    (gaussianSmoothingKernel_finiteOrder u) (by norm_num : |(1:ℝ)| ≤ 1) habs
    one_ne_zero hy.ne
    (gaussianSmoothedContinuation_integrable h ha one_ne_zero (by simpa using hσ))
    (gaussianSmoothedContinuation_integrable h ha hy.ne hσy)
    (gaussianSmoothingKernel_div_integrable u one_ne_zero)
    (gaussianSmoothingKernel_div_integrable u hy.ne)
  change _ = _ + F 0*(gaussianSmoothingMass u 1 - gaussianSmoothingMass u y) at hs
  rw [gaussianSmoothingMass_difference u (by norm_num) habs one_ne_zero hy.ne] at hs
  simpa only [F, s, add_zero, value] using hs

theorem smoothed_pole_ratio_le {σ t x v : ℝ} (hσ : σ < 1) (hx : |x| ≤ 1) (m : ℕ) :
    ‖((line σ t+line x v-1)/(line σ t-1))^m‖ ≤ ((1-σ)⁻¹+1)^m * (1+|v|)^m := by
  have hs : 0 < 1-σ := sub_pos.mpr hσ
  have hsn : 1-σ ≤ ‖line σ t-1‖ := by
    have h := Complex.abs_re_le_norm (line σ t-1)
    simpa only [Complex.sub_re, line_re, Complex.one_re, abs_of_neg (sub_neg.mpr hσ),
      neg_sub] using h
  have hsd : 0 < ‖line σ t-1‖ := hs.trans_le hsn
  have he : line σ t+line x v-1 = (line σ t-1)+line x v := by ring
  rw [norm_pow, norm_div, he, ← mul_pow]
  apply pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hsd.le)
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) hsd.le).trans ?_
  rw [add_div, div_self hsd.ne']
  refine (add_le_add (le_refl (1:ℝ)) (((div_le_div_of_nonneg_right (line_norm_le hx v)
    hsd.le)).trans (div_le_div_of_nonneg_left (by positivity) hs hsn))).trans ?_
  rw [div_eq_mul_inv]
  linarith [abs_nonneg v]

theorem Continuation.smoothed_left_bound {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) (ha : a 1 = 1)
    {σ σ' b : ℝ} (hσ : σ < 1) (hσ'₀ : 1/2 ≤ σ') (hσ'₁ : σ' < 1) (hsum : 1 < σ + σ')
    (hb : 0 ≤ b) :
    ∃ C ≥ (0:ℝ), ∀ T ≥ (2:ℝ), ∀ t : ℝ, |t| ≤ T →
      ‖∫ v : ℝ, (g (line σ t+line (1-σ'-σ) v)/(line σ t-1)^m) *
        gaussianSmoothingKernel (log (T^b)) (line (1-σ'-σ) v) / line (1-σ'-σ) v‖ ≤
      C + C*T^(b*(1-σ'-σ) + A.degree*(σ'-1/2))*
        (∫ v in -T..T, gaussianMomentKernel m v * ‖value m g (line σ' (t+v))‖) := by
  let y := 1-σ'-σ
  let q := A.degree*(σ'-1/2)
  let D := ((1-σ)⁻¹+1)^m * exp (y^2) / |y|
  have hdeg : 0 ≤ A.degree := by
    unfold Archimedean.degree
    exact mul_nonneg (by norm_num) (sum_nonneg (fun i _ => (A.hw i).le))
  have hq : 0 ≤ q := mul_nonneg hdeg (by linarith)
  have hy : y < 0 := by dsimp [y]; linarith
  have hy' : |y| ≤ 1 := by rw [abs_le]; dsimp [y]; constructor <;> linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨G,hG,hreflection⟩ := h.oscillation_reflection_bound hσ'₀ hσ'₁
  obtain ⟨j,B,hB,hgrowth⟩ := h.vertical_polynomial ha (σ := 1-σ') (by linarith)
  let C₀ := D*B*(2:ℝ)^j*(∫ v : ℝ, gaussianMomentKernel (m+j) v)
  let C₁ := D*G*(3:ℝ)^q
  have hC₀ : 0 ≤ C₀ := by
    have he : 0 ≤ ∫ v : ℝ, gaussianMomentKernel (m+j) v :=
      integral_nonneg (fun v => by unfold gaussianMomentKernel; positivity)
    dsimp only [C₀]
    positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₀+C₁, add_nonneg hC₀ hC₁, ?_⟩
  intro T hT t ht
  have hTp : 0 < T := by linarith
  have hT₁ : 1 ≤ T := by linarith
  let s := line σ t
  let J := Ioc (-T) T
  let U (v : ℝ) := (g (s+line y v)/(s-1)^m) *
    gaussianSmoothingKernel (log (T^b)) (line y v) / line y v
  have hline (v : ℝ) : s+line y v = line (1-σ') (t+v) := by
    unfold s line y
    push_cast
    ring
  have hbase (v : ℝ) : ‖U v‖ ≤
      D*T^(b*y)*gaussianMomentKernel m v * ‖value m g (line (1-σ') (t+v))‖ := by
    have hd : s+line y v-1 ≠ 0 := by
      rw [hline]
      exact sub_ne_zero.mpr (fun h => by have he := congrArg Complex.re h; simp at he; linarith)
    have hg : g (s+line y v) = ((s+line y v-1)^m)*value m g (s+line y v) := by
      unfold value
      rw [mul_comm ((s+line y v-1)^m), div_mul_cancel₀ _ (pow_ne_zero _ hd)]
    have he : log (T^b)*y = log T*(b*y) := by rw [log_rpow hTp]; ring
    have hu' : U v = ((s+line y v-1)/(s-1))^m * value m g (s+line y v) *
        gaussianSmoothingKernel (log (T^b)) (line y v) / line y v := by
      unfold U
      rw [hg,div_pow]
      ring
    rw [hu', norm_div, norm_mul, norm_mul,
      gaussianSmoothingKernel_vertical_norm, exp_add, he, ← rpow_def_of_pos hTp, hline]
    have hnorm : |y| ≤ ‖line y v‖ := by simpa using Complex.abs_re_le_norm (line y v)
    refine ((div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hy.ne) hnorm).trans ?_)
    rw [← hline]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (smoothed_pole_ratio_le hσ hy' m) (norm_nonneg _))
      (by positivity)) (abs_nonneg y)).trans_eq ?_
    unfold D gaussianMomentKernel
    rw [hline]
    ring
  have htail (v : ℝ) (hv : v ∈ Jᶜ) : ‖U v‖ ≤ D*B*(2:ℝ)^j*gaussianMomentKernel (m+j) v := by
    have hv' : T ≤ |v| := by
      have hv'' : ¬((-T)<v ∧ v ≤ T) := hv
      rcases not_and_or.mp hv'' with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · exact (not_le.mp h).le.trans (le_abs_self _)
    have htv : 1+|t+v| ≤ 2*(1+|v|) := by linarith [abs_add_le t v, ht.trans hv']
    have hgrowth' := hgrowth (t+v)
    rw [rpow_natCast] at hgrowth'
    refine (hbase v).trans ?_
    have hpower : T^(b*y) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hT₁
      (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
    have hgj := (hgrowth'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) htv j) hB.le))
    apply (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower hD)
      (by unfold gaussianMomentKernel; positivity)) hgj (norm_nonneg _)
      (by unfold gaussianMomentKernel; positivity)).trans_eq
    simp only [mul_one, gaussianMomentKernel, mul_pow, pow_add]
    ring
  have hbulk (v : ℝ) (hv : v ∈ J) : ‖U v‖ ≤ C₁*T^(b*y+q) *
      (gaussianMomentKernel m v * ‖value m g (line σ' (t+v))‖) := by
    have hv' : |v| ≤ T := abs_le.mpr ⟨hv.1.le,hv.2⟩
    have htv : 1+|t+v| ≤ 3*T := by linarith [abs_add_le t v, ht, hv']
    have hg := (hreflection (t+v)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by positivity) htv hq) hG.le) (norm_nonneg _))
    refine (hbase v).trans ((mul_le_mul_of_nonneg_left hg
      (by unfold gaussianMomentKernel; positivity)).trans_eq ?_)
    dsimp [C₁, q]
    rw [mul_rpow (by norm_num) hTp.le, rpow_add hTp]
    ring
  have hu : Integrable U :=
    gaussianSmoothedContinuation_integrable h ha hy.ne (by dsimp [y]; linarith)
  have hi : Integrable (gaussianMomentKernel (m+j)) := integrable_polynomial_gaussian _
  have hGm : Continuous (gaussianMomentKernel m) := by unfold gaussianMomentKernel; fun_prop
  have hvF := h.continuous_vertical hσ'₁.ne
  have hBint : IntegrableOn (fun v => gaussianMomentKernel m v *
      ‖value m g (line σ' (t+v))‖) J :=
    (hGm.mul ((hvF.comp (continuous_const.add continuous_id)).norm)).integrableOn_Ioc
  change ‖∫ v : ℝ, U v‖ ≤ _
  rw [← integral_add_compl (s := J) measurableSet_Ioc hu]
  refine (norm_add_le _ _).trans ?_
  change ‖∫ v in Ioc (-T) T, U v‖ + ‖∫ v in Jᶜ, U v‖ ≤ _
  rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have h₁ := norm_integral_le_of_norm_le (hBint.const_mul (C₁*T^(b*y+q)))
    ((ae_restrict_mem measurableSet_Ioc).mono hbulk)
  have h₂ := norm_integral_le_of_norm_le ((hi.const_mul (D*B*2^j)).integrableOn (s := Jᶜ))
    ((ae_restrict_mem measurableSet_Ioc.compl).mono htail)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at h₁
  dsimp only [J] at h₁
  rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at h₁
  rw [integral_const_mul] at h₂
  have h₂' : ‖∫ v in Jᶜ, U v‖ ≤ C₀ := h₂.trans
    (mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun v => by unfold gaussianMomentKernel; positivity)) hi) (by positivity))
  refine (add_le_add h₁ h₂').trans ?_
  have hpos : 0 ≤ ∫ v in -T..T, gaussianMomentKernel m v * ‖value m g (line σ' (t+v))‖ :=
    intervalIntegral.integral_nonneg_of_forall (by linarith)
      (fun _ => by unfold gaussianMomentKernel; positivity)
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show C₁ ≤ C₀+C₁ from le_add_of_nonneg_left hC₀) (rpow_nonneg hTp.le (b*y+q))) hpos
  change _ ≤ C₀+C₁+(C₀+C₁)*T^(b*y+q)*_
  linarith

end Selberg
