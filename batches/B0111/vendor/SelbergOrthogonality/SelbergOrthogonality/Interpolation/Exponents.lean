module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import SelbergOrthogonality.Interpolation.Kappa

@[expose] public section

noncomputable section

open Real

namespace Selberg.Interpolation

theorem pow_small {X M a b c δ : ℝ} (hX : 1 ≤ X) (hM : 1 ≤ M) (hMX : M ≤ X ^ (18 / 25 : ℝ))
    (hb : 0 ≤ b + δ) (habc : a + 18 / 25 * (b + δ) ≤ c) :
    X ^ a * M ^ b ≤ X ^ c * M ^ (-δ) := by
  have hX0 : 0 < X := by linarith
  have hM0 : 0 < M := by linarith
  have h1 : M ^ b = M ^ (b + δ) * M ^ (-δ) := by rw [← rpow_add hM0]; ring_nf
  have h2 : M ^ (b + δ) ≤ X ^ (18 / 25 * (b + δ)) := by
    rw [rpow_mul hX0.le]; exact rpow_le_rpow hM0.le hMX hb
  have h3 : X ^ a * X ^ (18 / 25 * (b + δ)) ≤ X ^ c := by
    rw [← rpow_add hX0]; exact rpow_le_rpow_of_exponent_le hX habc
  rw [h1, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc X ^ a * M ^ (b + δ) ≤ X ^ a * X ^ (18 / 25 * (b + δ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ X ^ c := h3

theorem pow_large {X M a b c δ : ℝ} (hX : 1 ≤ X) (hMX : X ^ (18 / 25 : ℝ) < M)
    (hb : b + δ ≤ 0) (habc : a + 18 / 25 * (b + δ) ≤ c) :
    X ^ a * M ^ b ≤ X ^ c * M ^ (-δ) := by
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < X ^ (18 / 25 : ℝ) := rpow_pos_of_pos hX0 _
  have hM0 : 0 < M := hT0.trans hMX
  have h1 : M ^ b = M ^ (b + δ) * M ^ (-δ) := by rw [← rpow_add hM0]; ring_nf
  have h2 : M ^ (b + δ) ≤ X ^ (18 / 25 * (b + δ)) := by
    rw [rpow_mul hX0.le]; exact rpow_le_rpow_of_nonpos hT0 hMX.le hb
  have h3 : X ^ a * X ^ (18 / 25 * (b + δ)) ≤ X ^ c := by
    rw [← rpow_add hX0]; exact rpow_le_rpow_of_exponent_le hX habc
  rw [h1, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc X ^ a * M ^ (b + δ) ≤ X ^ a * X ^ (18 / 25 * (b + δ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ X ^ c := h3

theorem small_coef {C1 ε ϖ X M H u : ℝ} (hC1 : 0 ≤ C1) (hX : 1 ≤ X) (hM : 1 ≤ M) (hH : 0 < H)
    (hHu : H ≤ 2 * X ^ (1 - u)) :
    C1 * (M * X) ^ ε * √M * (M * X) ^ (-ϖ) * (H / X) ^ (199 / 100 : ℝ) ≤
      4 * C1 * (X ^ (ε - ϖ - 199 / 100 * u) * M ^ (ε + 1 / 2 - ϖ)) := by
  have hX0 : 0 < X := by linarith
  have hM0 : 0 < M := by linarith
  have hHX : H / X ≤ 2 * X ^ (-u) := by
    rw [div_le_iff₀ hX0, mul_assoc, ← rpow_add_one hX0.ne']
    ring_nf; ring_nf at hHu; linarith
  have h1 : (H / X) ^ (199 / 100 : ℝ) ≤ 4 * X ^ (-(199 / 100) * u) := by
    calc (H / X) ^ (199 / 100 : ℝ) ≤ (2 * X ^ (-u)) ^ (199 / 100 : ℝ) :=
          rpow_le_rpow (by positivity) hHX (by norm_num)
      _ = 2 ^ (199 / 100 : ℝ) * X ^ (-(199 / 100) * u) := by
          rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul hX0.le]; ring_nf
      _ ≤ 4 * X ^ (-(199 / 100) * u) := by
          gcongr
          calc (2 : ℝ) ^ (199 / 100 : ℝ) ≤ 2 ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
  have h2 : (M * X) ^ ε * √M * (M * X) ^ (-ϖ) = X ^ (ε - ϖ) * M ^ (ε + 1 / 2 - ϖ) := by
    rw [mul_rpow hM0.le hX0.le, mul_rpow hM0.le hX0.le, sqrt_eq_rpow]
    have e1 : M ^ (ε + 1 / 2 - ϖ) = M ^ ε * M ^ (1 / 2 : ℝ) * M ^ (-ϖ) := by
      rw [← rpow_add hM0, ← rpow_add hM0]; ring_nf
    have e2 : X ^ (ε - ϖ) = X ^ ε * X ^ (-ϖ) := by rw [← rpow_add hX0]; ring_nf
    rw [e1, e2]; ring
  have h3 : X ^ (ε - ϖ) * X ^ (-(199 / 100) * u) = X ^ (ε - ϖ - 199 / 100 * u) := by
    rw [← rpow_add hX0]; ring_nf
  calc C1 * (M * X) ^ ε * √M * (M * X) ^ (-ϖ) * (H / X) ^ (199 / 100 : ℝ)
      = C1 * ((M * X) ^ ε * √M * (M * X) ^ (-ϖ)) * (H / X) ^ (199 / 100 : ℝ) := by ring
    _ = C1 * (X ^ (ε - ϖ) * M ^ (ε + 1 / 2 - ϖ)) * (H / X) ^ (199 / 100 : ℝ) := by rw [h2]
    _ ≤ C1 * (X ^ (ε - ϖ) * M ^ (ε + 1 / 2 - ϖ)) * (4 * X ^ (-(199 / 100) * u)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 * C1 * ((X ^ (ε - ϖ) * X ^ (-(199 / 100) * u)) * M ^ (ε + 1 / 2 - ϖ)) := by ring
    _ = _ := by rw [h3]

theorem large_coef1 {C3 ε ϖ X M y : ℝ} (hC3 : 0 ≤ C3) (_hε : 0 ≤ ε) (hϖ : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1 / 3)
    (hX : 1 ≤ X) (hM : 1 ≤ M) (hy : X ≤ y) (hy2 : y ≤ 2 * X) :
    kapWindowBound * (C3 * M ^ ε * √(M ^ (1 / 50 : ℝ) + 1)) * (3 * M * y) ^ ϖ / (M ^ (1 / 50 : ℝ) * y) ≤
      4 * kapWindowBound * C3 * (X ^ (ϖ - 1) * M ^ (ε + ϖ - 1 / 100)) := by
  have hWin := kapWindowBound_nonneg
  have hX0 : 0 < X := by linarith
  have hM0 : 0 < M := by linarith
  have hy0 : 0 < y := by linarith
  set B := M ^ (1 / 50 : ℝ) with hB
  have hB1 : 1 ≤ B := one_le_rpow hM (by norm_num)
  have hB0 : 0 < B := by linarith
  have hsq : √(B + 1) ≤ 2 * B ^ (1 / 2 : ℝ) := by
    rw [← sqrt_eq_rpow]
    have : √(B + 1) ≤ √(4 * B) := sqrt_le_sqrt (by linarith)
    rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)] at this
    exact this
  have h6 : (6 : ℝ) ^ ϖ ≤ 2 := by
    calc (6 : ℝ) ^ ϖ ≤ 6 ^ (1 / 3 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hϖ1
      _ ≤ 2 := by
        rw [show (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) by
          rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num]
        exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h3 : (3 * M * y) ^ ϖ ≤ 2 * (M ^ ϖ * X ^ ϖ) := by
    calc (3 * M * y) ^ ϖ ≤ (6 * M * X) ^ ϖ := rpow_le_rpow (by positivity) (by nlinarith) hϖ
      _ = 6 ^ ϖ * (M ^ ϖ * X ^ ϖ) := by
          rw [mul_rpow (by positivity) hX0.le, mul_rpow (by norm_num) hM0.le]; ring
      _ ≤ 2 * (M ^ ϖ * X ^ ϖ) := mul_le_mul_of_nonneg_right h6 (by positivity)
  have hBy : 1 / (B * y) ≤ B⁻¹ * X⁻¹ := by
    rw [one_div, mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hX0 hy) (by positivity)
  have eB : B ^ (1 / 2 : ℝ) * B⁻¹ = M ^ (-(1 / 100) : ℝ) := by
    rw [hB, ← rpow_neg_one, ← rpow_mul hM0.le, ← rpow_mul hM0.le, ← rpow_add hM0]; norm_num
  have eX : X ^ ϖ * X⁻¹ = X ^ (ϖ - 1) := by
    rw [← rpow_neg_one, ← rpow_add hX0]; ring_nf
  have eM : M ^ ε * M ^ ϖ * M ^ (-(1 / 100) : ℝ) = M ^ (ε + ϖ - 1 / 100) := by
    rw [← rpow_add hM0, ← rpow_add hM0]; ring_nf
  calc kapWindowBound * (C3 * M ^ ε * √(B + 1)) * (3 * M * y) ^ ϖ / (B * y)
      = kapWindowBound * (C3 * M ^ ε * √(B + 1)) * (3 * M * y) ^ ϖ * (1 / (B * y)) := by ring
    _ ≤ kapWindowBound * (C3 * M ^ ε * (2 * B ^ (1 / 2 : ℝ))) * (2 * (M ^ ϖ * X ^ ϖ)) * (B⁻¹ * X⁻¹) := by
        gcongr
    _ = 4 * kapWindowBound * C3 * ((X ^ ϖ * X⁻¹) * (M ^ ε * M ^ ϖ * (B ^ (1 / 2 : ℝ) * B⁻¹))) := by ring
    _ = _ := by rw [eB, eX, eM]

theorem large_coef2 {C2 ε ϖ X M y : ℝ} (hC2 : 0 ≤ C2) (hϖ : 0 ≤ ϖ) (hX : 1 ≤ X) (hM : 1 ≤ M)
    (hy : X ≤ y) :
    C2 * M ^ (1 / 2 + ε) * (M * y) ^ (-ϖ) * (M ^ (1 / 50 : ℝ) / M) ^ (199 / 100 : ℝ) ≤
      C2 * (X ^ (-ϖ) * M ^ (1 / 2 + ε - ϖ - 9751 / 5000)) := by
  have hX0 : 0 < X := by linarith
  have hM0 : 0 < M := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : (M * y) ^ (-ϖ) ≤ M ^ (-ϖ) * X ^ (-ϖ) := by
    rw [← mul_rpow hM0.le hX0.le]
    exact rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  have h2 : (M ^ (1 / 50 : ℝ) / M) ^ (199 / 100 : ℝ) = M ^ (-(9751 / 5000) : ℝ) := by
    rw [div_eq_mul_inv, ← rpow_neg_one M, ← rpow_add hM0, ← rpow_mul hM0.le]; norm_num
  have h3 : M ^ (1 / 2 + ε) * M ^ (-ϖ) * M ^ (-(9751 / 5000) : ℝ) = M ^ (1 / 2 + ε - ϖ - 9751 / 5000) := by
    rw [← rpow_add hM0, ← rpow_add hM0]; ring_nf
  rw [h2]
  calc C2 * M ^ (1 / 2 + ε) * (M * y) ^ (-ϖ) * M ^ (-(9751 / 5000) : ℝ)
      ≤ C2 * M ^ (1 / 2 + ε) * (M ^ (-ϖ) * X ^ (-ϖ)) * M ^ (-(9751 / 5000) : ℝ) := by gcongr
    _ = C2 * (X ^ (-ϖ) * (M ^ (1 / 2 + ε) * M ^ (-ϖ) * M ^ (-(9751 / 5000) : ℝ))) := by ring
    _ = _ := by rw [h3]

end Selberg.Interpolation
