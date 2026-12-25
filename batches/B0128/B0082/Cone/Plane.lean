module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

@[expose] public section

namespace B0082

open Real

noncomputable def polar (r α : ℝ) : ℂ := ⟨r * Real.cos α, r * Real.sin α⟩

theorem norm_polar_sub_polar_sq (r r' α β : ℝ) :
    ‖polar r α - polar r' β‖ ^ 2 = r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos (α - β) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [polar, Complex.sub_re, Complex.sub_im, Real.cos_sub]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq α + r' ^ 2 * Real.sin_sq_add_cos_sq β

theorem norm_polar_sub_polar (r r' α β : ℝ) :
    ‖polar r α - polar r' β‖ = √(r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos (α - β)) := by
  rw [← norm_polar_sub_polar_sq, Real.sqrt_sq (norm_nonneg _)]

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (α : ℝ) : ‖polar r α‖ = r := by
  have h : ‖polar r α‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [polar]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq α
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_sq hr]

theorem norm_sub_sq_eq_arg (z₁ z₂ : ℂ) : ‖z₁ - z₂‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 -
    2 * ‖z₁‖ * ‖z₂‖ * Real.cos (Complex.arg z₁ - Complex.arg z₂) := by
  have h1 := Complex.norm_mul_cos_arg z₁
  have h2 := Complex.norm_mul_sin_arg z₁
  have h3 := Complex.norm_mul_cos_arg z₂
  have h4 := Complex.norm_mul_sin_arg z₂
  have n1 : ‖z₁‖ ^ 2 = z₁.re ^ 2 + z₁.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have n2 : ‖z₂‖ ^ 2 = z₂.re ^ 2 + z₂.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have n3 : ‖z₁ - z₂‖ ^ 2 = (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [n1, n2, n3, Real.cos_sub]
  linear_combination (2 * ‖z₂‖ * Real.cos (Complex.arg z₂)) * h1 + 2 * z₁.re * h3 +
    (2 * ‖z₂‖ * Real.sin (Complex.arg z₂)) * h2 + 2 * z₁.im * h4

theorem cos_le_cos_of_abs_le {x y : ℝ} (h : |x| ≤ y) (hy : y ≤ π) :
    Real.cos y ≤ Real.cos x := by
  rw [← Real.cos_abs x]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hy h

theorem cos_le_cos_of_mem {b x : ℝ} (hb : 0 ≤ b) (h1 : b ≤ x)
    (h2 : x ≤ 2 * π - b) : Real.cos x ≤ Real.cos b := by
  rcases le_or_gt x π with hx | hx
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hb hx h1
  · rw [← Real.cos_two_pi_sub x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hb (by linarith) (by linarith)

theorem lineMap_polar_re (r₁ r₂ a t : ℝ) :
    (AffineMap.lineMap (polar r₁ 0) (polar r₂ a) t : ℂ).re =
      (1 - t) * r₁ + t * (r₂ * Real.cos a) := by
  rw [AffineMap.lineMap_apply_module]
  simp [polar]

theorem lineMap_polar_im (r₁ r₂ a t : ℝ) :
    (AffineMap.lineMap (polar r₁ 0) (polar r₂ a) t : ℂ).im = t * (r₂ * Real.sin a) := by
  rw [AffineMap.lineMap_apply_module]
  simp [polar]

theorem arg_lineMap_polar_mem {r₁ r₂ a t : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ha : 0 ≤ a)
    (haπ : a < π) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Complex.arg (AffineMap.lineMap (polar r₁ 0) (polar r₂ a) t) ∧
      Complex.arg (AffineMap.lineMap (polar r₁ 0) (polar r₂ a) t) ≤ a := by
  set z : ℂ := AffineMap.lineMap (polar r₁ 0) (polar r₂ a) t with hz
  have hre := lineMap_polar_re r₁ r₂ a t
  have him := lineMap_polar_im r₁ r₂ a t
  rw [← hz] at hre him
  have hsin : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha haπ.le
  have him0 : 0 ≤ z.im := by rw [him]; positivity
  refine ⟨Complex.arg_nonneg_iff.mpr him0, ?_⟩
  by_contra hlt
  push Not at hlt
  have hz0 : z ≠ 0 := by
    rintro h0
    rw [h0, Complex.arg_zero] at hlt
    linarith
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hθ := Complex.arg_le_pi z
  have hs : ‖z‖ * Real.sin (Complex.arg z - a) = -((1 - t) * r₁ * Real.sin a) := by
    rw [Real.sin_sub]
    have h1 := Complex.norm_mul_cos_arg z
    have h2 := Complex.norm_mul_sin_arg z
    linear_combination Real.cos a * h2 - Real.sin a * h1 - Real.sin a * hre + Real.cos a * him
  have hneg : Real.sin (Complex.arg z - a) ≤ 0 := by
    have : ‖z‖ * Real.sin (Complex.arg z - a) ≤ 0 := by
      rw [hs]
      have : 0 ≤ (1 - t) * r₁ * Real.sin a := by
        have : 0 ≤ 1 - t := by linarith
        positivity
      linarith
    exact nonpos_of_mul_nonpos_right this hnorm
  rcases lt_or_eq_of_le (show Complex.arg z - a ≤ π by linarith) with hlt' | heq
  · have := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt'
    linarith
  · have ha0 : a = 0 := by linarith
    have hpi : Complex.arg z = π := by linarith
    have hre0 := (Complex.arg_eq_pi_iff.mp hpi).1
    rw [hre, ha0, Real.cos_zero] at hre0
    nlinarith

theorem lineMap_polar_sub (r₁ r₂ a s t : ℝ) :
    ‖(AffineMap.lineMap (polar r₁ 0) (polar r₂ a) s : ℂ) -
      AffineMap.lineMap (polar r₁ 0) (polar r₂ a) t‖ = |s - t| * ‖polar r₁ 0 - polar r₂ a‖ := by
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
    show (1 - s) • polar r₁ 0 + s • polar r₂ a - ((1 - t) • polar r₁ 0 + t • polar r₂ a) =
      (t - s) • (polar r₁ 0 - polar r₂ a) by simp only [sub_smul, smul_sub, one_smul]; abel,
    norm_smul, Real.norm_eq_abs,
    abs_sub_comm]

theorem norm_lineMap_polar_half_sq (r₁ r₂ a : ℝ) :
    ‖(AffineMap.lineMap (polar r₁ 0) (polar r₂ a) (1 / 2 : ℝ) : ℂ)‖ ^ 2 =
      r₁ ^ 2 / 2 + r₂ ^ 2 / 2 - ‖polar r₁ 0 - polar r₂ a‖ ^ 2 / 4 := by
  rw [norm_polar_sub_polar_sq, Complex.sq_norm, Complex.normSq_apply, lineMap_polar_re,
    lineMap_polar_im, zero_sub, Real.cos_neg]
  linear_combination r₂ ^ 2 / 4 * Real.sin_sq_add_cos_sq a

theorem norm_mul_cos_arg_sub (z : ℂ) (ψ : ℝ) :
    ‖z‖ * Real.cos (Complex.arg z - ψ) = z.re * Real.cos ψ + z.im * Real.sin ψ := by
  rw [Real.cos_sub, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
  ring

end B0082
