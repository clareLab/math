module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory
namespace Selberg

theorem sq_le_of_forall {P A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → 2 * |P| ≤ l * A + B / l) : P ^ 2 ≤ A * B := by
  rcases (abs_nonneg P).eq_or_lt with h0 | hp
  · rw [← sq_abs, ← h0]; simp; positivity
  rcases hA.eq_or_lt with hA0 | hApos
  · exfalso
    have := h ((B + 1) / |P|) (by positivity)
    rw [← hA0, mul_zero, zero_add] at this
    have h2 : B / ((B + 1) / |P|) = B * |P| / (B + 1) := by field_simp
    rw [h2] at this
    have h3 : B * |P| / (B + 1) ≤ |P| := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · have := h (|P| / A) (by positivity)
    have h2 : |P| / A * A + B / (|P| / A) = |P| + A * B / |P| := by field_simp
    rw [h2] at this
    have h3 : |P| ≤ A * B / |P| := by linarith
    rw [le_div_iff₀ hp] at h3
    rw [← sq_abs]
    nlinarith

theorem sq_integral_le {f w : ℝ → ℝ} (hf : Continuous f) (hw : Continuous w)
    (hw0 : ∀ y, 0 ≤ w y) {a b : ℝ} (hab : a ≤ b) :
    (∫ y in a..b, w y * f y) ^ 2 ≤ (∫ y in a..b, w y) * ∫ y in a..b, w y * f y ^ 2 := by
  have hB : 0 ≤ ∫ y in a..b, w y := intervalIntegral.integral_nonneg hab fun y _ => hw0 y
  have hA : 0 ≤ ∫ y in a..b, w y * f y ^ 2 :=
    intervalIntegral.integral_nonneg hab fun y _ => mul_nonneg (hw0 y) (sq_nonneg _)
  rw [mul_comm]
  refine sq_le_of_forall hA hB fun l hl => ?_
  have hi1 : IntervalIntegrable (fun y => w y * f y) volume a b := (hw.mul hf).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y => l * (w y * f y ^ 2) + w y / l) volume a b :=
    (((hw.mul (hf.pow 2)).const_smul l).add (hw.div_const l)).intervalIntegrable _ _
  have key : ∀ y, 2 * |w y * f y| ≤ l * (w y * f y ^ 2) + w y / l := by
    intro y
    rw [abs_mul, abs_of_nonneg (hw0 y)]
    have h1 : 2 * |f y| ≤ l * f y ^ 2 + 1 / l := by
      have : 0 ≤ (l * |f y| - 1) ^ 2 := sq_nonneg _
      have e : l * f y ^ 2 + 1 / l - 2 * |f y| = (l * |f y| - 1) ^ 2 / l := by
        field_simp
        rw [← sq_abs (f y)]
        ring
      have : 0 ≤ (l * |f y| - 1) ^ 2 / l := by positivity
      linarith
    calc 2 * (w y * |f y|) = w y * (2 * |f y|) := by ring
      _ ≤ w y * (l * f y ^ 2 + 1 / l) := mul_le_mul_of_nonneg_left h1 (hw0 y)
      _ = l * (w y * f y ^ 2) + w y / l := by field_simp
  calc 2 * |∫ y in a..b, w y * f y| ≤ 2 * ∫ y in a..b, |w y * f y| := by
        gcongr
        exact intervalIntegral.abs_integral_le_integral_abs hab
    _ = ∫ y in a..b, 2 * |w y * f y| := by rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ y in a..b, (l * (w y * f y ^ 2) + w y / l) :=
        intervalIntegral.integral_mono_on hab ((hi1.abs).const_mul 2) hi2 fun y _ => key y
    _ = l * (∫ y in a..b, w y * f y ^ 2) + (∫ y in a..b, w y) / l := by
        rw [intervalIntegral.integral_add (f := fun y => l * (w y * f y ^ 2)) (g := fun y => w y / l)
          ((hw.mul (hf.pow 2)).intervalIntegrable _ _ |>.const_mul l)
          ((hw.div_const l).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_div]

theorem conv_sq_le {φ w : ℝ → ℝ} (hφ : Continuous φ) (hw : Continuous w) (hw0 : ∀ y, 0 ≤ w y)
    {a b H : ℝ} (hab : a ≤ b) (hH : 0 ≤ H) :
    ∫ t in a..b, (∫ y in -H..H, w y * φ (t + y)) ^ 2 ≤
      (∫ y in -H..H, w y) ^ 2 * ∫ τ in (a - H)..(b + H), φ τ ^ 2 := by
  have hHH : -H ≤ H := by linarith
  set B := ∫ y in -H..H, w y with hBdef
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hHH fun y _ => hw0 y
  set Φ := ∫ τ in (a - H)..(b + H), φ τ ^ 2 with hΦ
  have hpt : ∀ t, (∫ y in -H..H, w y * φ (t + y)) ^ 2 ≤
      B * ∫ y in -H..H, w y * φ (t + y) ^ 2 := fun t =>
    sq_integral_le (hφ.comp (continuous_const.add continuous_id)) hw hw0 hHH
  let Q : ℝ → ℝ → ℝ := fun y t => w y * φ (t + y) ^ 2
  have hQc : Continuous (Function.uncurry Q) := by
    unfold Function.uncurry Q; fun_prop
  let μ := (volume : Measure ℝ).restrict (Ioc (-H) H)
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have hQ : Integrable (Function.uncurry Q) (μ.prod ν) := by
    have hI := hQc.continuousOn.integrableOn_compact (μ := volume.prod volume)
      ((isCompact_Icc (a := -H) (b := H)).prod (isCompact_Icc (a := a) (b := b)))
    unfold μ ν
    rw [Measure.prod_restrict]
    exact hI.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hinner : ∀ y ∈ Ioc (-H) H, ∫ t, Q y t ∂ν ≤ w y * Φ := by
    intro y hy
    unfold Q ν
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (hw0 y)
    rw [← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_add_right (f := fun t => φ t ^ 2)]
    exact intervalIntegral.integral_mono_interval (by linarith [hy.1]) (by linarith)
      (by linarith [hy.2]) (ae_of_all _ fun _ => sq_nonneg _) ((hφ.pow 2).intervalIntegrable _ _)
  have hswap : ∫ t in a..b, ∫ y in -H..H, w y * φ (t + y) ^ 2 = ∫ y, ∫ t, Q y t ∂ν ∂μ := by
    rw [intervalIntegral.integral_of_le hab]
    simp_rw [intervalIntegral.integral_of_le hHH]
    exact (integral_integral_swap hQ).symm
  have hle : ∫ y, ∫ t, Q y t ∂ν ∂μ ≤ ∫ y, w y * Φ ∂μ := by
    apply integral_mono_ae hQ.integral_prod_left
    · exact (hw.integrableOn_Icc (a := -H) (b := H)).mono_set Ioc_subset_Icc_self |>.mul_const Φ
    · exact (ae_restrict_mem measurableSet_Ioc).mono hinner
  have hwμ : ∫ y, w y * Φ ∂μ = B * Φ := by
    unfold μ
    rw [integral_mul_const, hBdef, intervalIntegral.integral_of_le hHH]
  calc ∫ t in a..b, (∫ y in -H..H, w y * φ (t + y)) ^ 2
      ≤ ∫ t in a..b, B * ∫ y in -H..H, w y * φ (t + y) ^ 2 := by
        apply intervalIntegral.integral_mono_on hab
        · apply Continuous.intervalIntegrable
          apply Continuous.pow
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (by fun_prop) _ _
        · apply Continuous.intervalIntegrable
          apply Continuous.mul continuous_const
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (by fun_prop) _ _
        · exact fun t _ => hpt t
    _ = B * ∫ y, ∫ t, Q y t ∂ν ∂μ := by rw [intervalIntegral.integral_const_mul, hswap]
    _ ≤ B * (B * Φ) := by rw [← hwμ]; exact mul_le_mul_of_nonneg_left hle hB
    _ = B ^ 2 * Φ := by ring

end Selberg
