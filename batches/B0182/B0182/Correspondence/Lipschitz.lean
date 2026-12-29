module

public import B0182.HostKra.Average
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Normed.MulAction

@[expose] public section

namespace B0182

open MeasureTheory Metric
open scoped NNReal ComplexConjugate

section Retraction

noncomputable def radialRetraction (z : ℂ) : ℂ := ((max 1 ‖z‖)⁻¹ : ℝ) * z

theorem one_le_max_norm (z : ℂ) : (1 : ℝ) ≤ max 1 ‖z‖ := le_max_left _ _

theorem continuous_radialRetraction : Continuous radialRetraction :=
  (Complex.continuous_ofReal.comp ((continuous_const.max continuous_norm).inv₀ fun z =>
    (zero_lt_one.trans_le (one_le_max_norm z)).ne')).mul continuous_id

theorem norm_radialRetraction_le (z : ℂ) : ‖radialRetraction z‖ ≤ 1 := by
  have h1 := one_le_max_norm z
  rw [radialRetraction, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (zero_lt_one.trans_le h1)), inv_mul_le_iff₀ (zero_lt_one.trans_le h1),
    mul_one]
  exact le_max_right _ _

theorem radialRetraction_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : radialRetraction z = z := by
  rw [radialRetraction, max_eq_left hz, inv_one, Complex.ofReal_one, one_mul]

theorem radialRetraction_of_one_lt {z : ℂ} (hz : 1 < ‖z‖) :
    radialRetraction z = ((‖z‖⁻¹ : ℝ) : ℂ) * z := by
  rw [radialRetraction, max_eq_right hz.le]

theorem norm_ofReal_mul_sub_sq (α β : ℝ) (z w : ℂ) :
    ‖(α : ℂ) * z - (β : ℂ) * w‖ ^ 2 =
      α ^ 2 * ‖z‖ ^ 2 + β ^ 2 * ‖w‖ ^ 2 - 2 * α * β * (z.re * w.re + z.im * w.im) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem re_mul_add_im_mul_le (z w : ℂ) : z.re * w.re + z.im * w.im ≤ ‖z‖ * ‖w‖ := by
  have hz : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hw : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h0 : 0 ≤ ‖z‖ * ‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, hz, hw]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  nlinarith

theorem norm_sub_sq_eq (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z.re * w.re + z.im * w.im) := by
  have h := norm_ofReal_mul_sub_sq 1 1 z w
  simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at h
  exact h

theorem norm_radialRetraction_sub_le {z w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖radialRetraction z - w‖ ≤ ‖z - w‖ := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · rw [radialRetraction_of_norm_le hz]
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans hz
  have hau : ‖z‖ * ‖z‖⁻¹ = 1 := mul_inv_cancel₀ hz0.ne'
  have hu1 : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz.le
  have hb : ‖z‖ * ‖w‖ * ‖z‖⁻¹ = ‖w‖ := by rw [mul_right_comm, hau, one_mul]
  have hu2 : (‖z‖⁻¹) ^ 2 * ‖z‖ ^ 2 = 1 := by rw [← mul_pow, mul_comm, hau, one_pow]
  have e1 : ‖radialRetraction z - w‖ ^ 2 = (‖z‖⁻¹) ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2 -
      2 * ‖z‖⁻¹ * (z.re * w.re + z.im * w.im) := by
    have h := norm_ofReal_mul_sub_sq (‖z‖⁻¹) 1 z w
    simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at h
    rw [radialRetraction_of_one_lt hz, h]
  have hs := re_mul_add_im_mul_le z w
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [e1, norm_sub_sq_eq, hu2]
  nlinarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.2 hu1),
    mul_le_mul_of_nonneg_right hw (sub_nonneg.2 hz.le), sq_nonneg (‖z‖ - 1)]

theorem norm_radialRetraction_sub_radialRetraction_le_of_one_lt {z w : ℂ} (hz : 1 < ‖z‖)
    (hw : 1 < ‖w‖) : ‖radialRetraction z - radialRetraction w‖ ≤ ‖z - w‖ := by
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans hz
  have hw0 : 0 < ‖w‖ := zero_lt_one.trans hw
  have hau : ‖z‖ * ‖z‖⁻¹ = 1 := mul_inv_cancel₀ hz0.ne'
  have hbv : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hw0.ne'
  have hu1 : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz.le
  have hv1 : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw.le
  have hv0 : 0 ≤ ‖w‖⁻¹ := inv_nonneg.2 hw0.le
  have huv : ‖z‖⁻¹ * ‖w‖⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hu1 hv0).trans (by rw [one_mul]; exact hv1)
  have hab : ‖z‖ * ‖w‖ * (‖z‖⁻¹ * ‖w‖⁻¹) = 1 := by
    rw [mul_mul_mul_comm, hau, hbv, one_mul]
  have hu2 : (‖z‖⁻¹) ^ 2 * ‖z‖ ^ 2 = 1 := by rw [← mul_pow, mul_comm, hau, one_pow]
  have hv2 : (‖w‖⁻¹) ^ 2 * ‖w‖ ^ 2 = 1 := by rw [← mul_pow, mul_comm, hbv, one_pow]
  have e1 : ‖radialRetraction z - radialRetraction w‖ ^ 2 =
      (‖z‖⁻¹) ^ 2 * ‖z‖ ^ 2 + (‖w‖⁻¹) ^ 2 * ‖w‖ ^ 2 -
        2 * ‖z‖⁻¹ * ‖w‖⁻¹ * (z.re * w.re + z.im * w.im) := by
    rw [radialRetraction_of_one_lt hz, radialRetraction_of_one_lt hw, norm_ofReal_mul_sub_sq]
  have hs := re_mul_add_im_mul_le z w
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [e1, norm_sub_sq_eq, hu2, hv2]
  nlinarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.2 huv), sq_nonneg (‖z‖ - ‖w‖)]

theorem lipschitzWith_radialRetraction : LipschitzWith 1 radialRetraction :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    rcases le_or_gt ‖w‖ 1 with hw | hw
    · rw [radialRetraction_of_norm_le hw]
      exact norm_radialRetraction_sub_le hw
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · rw [radialRetraction_of_norm_le hz, norm_sub_rev, norm_sub_rev z]
      exact norm_radialRetraction_sub_le hz
    exact norm_radialRetraction_sub_radialRetraction_le_of_one_lt hz hw

end Retraction

section Compact

variable (K : Type*) [MetricSpace K] [CompactSpace K]

omit [CompactSpace K] in
variable {K} in
theorem lipschitzWith_mul_of_norm_le {f g : K → ℂ} {Lf Lg Bf Bg : ℝ≥0} (hf : LipschitzWith Lf f)
    (hg : LipschitzWith Lg g) (hBf : ∀ x, ‖f x‖ ≤ Bf) (hBg : ∀ x, ‖g x‖ ≤ Bg) :
    LipschitzWith (Bf * Lg + Bg * Lf) fun x => f x * g x := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := hf.dist_le_mul x y
  have h2 := hg.dist_le_mul x y
  rw [dist_eq_norm] at h1 h2
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [dist_eq_norm, e]
  push_cast
  calc ‖f x * (g x - g y) + g y * (f x - f y)‖
      ≤ ‖f x‖ * ‖g x - g y‖ + ‖g y‖ * ‖f x - f y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ Bf * (Lg * dist x y) + Bg * (Lf * dist x y) :=
        add_le_add (mul_le_mul (hBf x) h2 (norm_nonneg _) Bf.coe_nonneg)
          (mul_le_mul (hBg y) h1 (norm_nonneg _) Bg.coe_nonneg)
    _ = (Bf * Lg + Bg * Lf) * dist x y := by ring

noncomputable def lipschitzStarSubalgebra : StarSubalgebra ℂ C(K, ℂ) where
  carrier := {f | ∃ L : ℝ≥0, LipschitzWith L f}
  mul_mem' := by
    rintro f g ⟨Lf, hf⟩ ⟨Lg, hg⟩
    exact ⟨‖f‖₊ * Lg + ‖g‖₊ * Lf, lipschitzWith_mul_of_norm_le hf hg
      (fun x => f.norm_coe_le_norm x) fun x => g.norm_coe_le_norm x⟩
  add_mem' := by
    rintro f g ⟨Lf, hf⟩ ⟨Lg, hg⟩
    exact ⟨Lf + Lg, hf.add hg⟩
  algebraMap_mem' r := ⟨0, LipschitzWith.of_dist_le_mul fun x y => by simp⟩
  star_mem' := by
    rintro f ⟨L, hf⟩
    exact ⟨L, LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [ContinuousMap.star_apply, Complex.star_def, Complex.dist_conj_conj] using
        hf.dist_le_mul x y⟩

theorem separatesPoints_lipschitzStarSubalgebra :
    (lipschitzStarSubalgebra K).SeparatesPoints := by
  intro x y hxy
  refine ⟨_, ⟨⟨fun z => (dist z y : ℂ),
    Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩, ⟨1, ?_⟩, rfl⟩, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [NNReal.coe_one, one_mul]
    change dist ((dist a y : ℝ) : ℂ) ((dist b y : ℝ) : ℂ) ≤ dist a b
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    exact dist_dist_dist_le_left a b y
  · change ((dist x y : ℝ) : ℂ) ≠ ((dist y y : ℝ) : ℂ)
    rw [dist_self, Complex.ofReal_zero]
    exact_mod_cast dist_ne_zero.2 hxy

theorem exists_lipschitzWith_norm_sub_lt (c : C(K, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℝ≥0) (g : K → ℂ), LipschitzWith L g ∧ ∀ x, ‖g x - c x‖ < δ := by
  have hc : c ∈ (lipschitzStarSubalgebra K).topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (separatesPoints_lipschitzStarSubalgebra K)]
    exact StarSubalgebra.mem_top
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at hc
  obtain ⟨g, hg, hcg⟩ := Metric.mem_closure_iff.1 hc δ hδ
  obtain ⟨L, hL⟩ := hg
  refine ⟨L, g, hL, fun x => ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist (f := c) (g := g) x).trans_lt hcg

theorem exists_lipschitzWith_integral_norm_sub_lt [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] {F : K → ℂ} (hF : Measurable F)
    (hF1 : ∀ x, ‖F x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℝ≥0) (g : K → ℂ), LipschitzWith L g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      ∫ x, ‖F x - g x‖ ∂μ < ε := by
  obtain ⟨c, hc, hci⟩ :=
    (integrable_of_bound (μ := μ) hF hF1).exists_boundedContinuous_integral_sub_le (half_pos hε)
  have hδ : 0 < ε / 8 := by positivity
  obtain ⟨L, l, hl, hlc⟩ := exists_lipschitzWith_norm_sub_lt K
    ⟨fun x => radialRetraction (c x), continuous_radialRetraction.comp c.continuous⟩ hδ
  set s : ℝ := (1 + ε / 8)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 (by linarith)
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hss : s * (1 + ε / 8) = 1 := inv_mul_cancel₀ (by linarith)
  have hl' : ∀ x, ‖l x - radialRetraction (c x)‖ < ε / 8 := hlc
  have hnorm : ∀ x, ‖s • l x‖ ≤ 1 := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have h1 : ‖l x‖ ≤ 1 + ε / 8 := by
      have := norm_le_norm_add_norm_sub' (l x) (radialRetraction (c x))
      have h2 := norm_radialRetraction_le (c x)
      have h3 := hl' x
      linarith
    calc s * ‖l x‖ ≤ s * (1 + ε / 8) := mul_le_mul_of_nonneg_left h1 hs0.le
      _ = 1 := hss
  have hpt : ∀ x, ‖F x - s • l x‖ ≤ ‖F x - c x‖ + ε / 4 := fun x => by
    have h1 : ‖F x - radialRetraction (c x)‖ ≤ ‖F x - c x‖ := by
      rw [norm_sub_rev, norm_sub_rev (F x)]
      exact norm_radialRetraction_sub_le (hF1 x)
    have h2 : ‖radialRetraction (c x) - s • radialRetraction (c x)‖ ≤ ε / 8 := by
      have e : radialRetraction (c x) - s • radialRetraction (c x) =
          (1 - s) • radialRetraction (c x) := by rw [sub_smul, one_smul]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs1)]
      have := norm_radialRetraction_le (c x)
      nlinarith
    have h3 : ‖s • radialRetraction (c x) - s • l x‖ ≤ ε / 8 := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, norm_sub_rev]
      nlinarith [hl' x, norm_nonneg (l x - radialRetraction (c x))]
    have e : F x - s • l x = (F x - radialRetraction (c x)) +
        (radialRetraction (c x) - s • radialRetraction (c x)) +
          (s • radialRetraction (c x) - s • l x) := by abel
    rw [e]
    refine norm_add₃_le.trans ?_
    linarith
  have hgm : Measurable fun x => s • l x := ((lipschitzWith_smul s).comp hl).continuous.measurable
  have hi1 : Integrable (fun x => ‖F x - s • l x‖) μ :=
    (integrable_of_bound (C := 2) (hF.sub hgm) fun x =>
      (norm_sub_le _ _).trans (by linarith [hF1 x, hnorm x])).norm
  have hi3 : Integrable (fun x => ‖F x - c x‖) μ :=
    ((integrable_of_bound (μ := μ) hF hF1).sub hci).norm
  have hi2 : Integrable (fun x => ‖F x - c x‖ + ε / 4) μ :=
    hi3.add (integrable_const _)
  refine ⟨‖s‖₊ * L, fun x => s • l x, (lipschitzWith_smul s).comp hl, hnorm, ?_⟩
  calc ∫ x, ‖F x - s • l x‖ ∂μ ≤ ∫ x, (‖F x - c x‖ + ε / 4) ∂μ :=
        integral_mono hi1 hi2 hpt
    _ = ∫ x, ‖F x - c x‖ ∂μ + ε / 4 := by
        rw [integral_add hi3 (integrable_const _)]
        simp
    _ < ε := by linarith

end Compact

end B0182
