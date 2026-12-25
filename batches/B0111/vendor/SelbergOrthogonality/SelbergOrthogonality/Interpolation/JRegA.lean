module

public import SelbergOrthogonality.Interpolation.JAux

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory
open scoped Classical ENNReal

namespace Selberg.Interpolation

theorem sqrt_div_le {H x : ℝ} (hH : 0 ≤ H) (hx : 0 < x) :
    √(H / x + 1) ≤ √H * x ^ (-(1 / 2) : ℝ) + 1 := by
  have e : √H * x ^ (-(1 / 2) : ℝ) = √(H / x) := by
    rw [Real.sqrt_div' _ hx.le, rpow_neg hx.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [e]
  have h0 : 0 ≤ √(H / x) := Real.sqrt_nonneg _
  have h1 : (√(H / x)) ^ 2 = H / x := Real.sq_sqrt (div_nonneg hH hx.le)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

theorem regA_arith {X H : ℝ} (hX : 1 < X) (hXH : X ^ (3 / 10 : ℝ) / 2 ≤ H) :
    2 * √H * √(X ^ (1 / 4 : ℝ)) + X ^ (1 / 4 : ℝ) ≤ 6 * H * X ^ (-(1 / 40) : ℝ) := by
  have hX0 : 0 < X := by linarith
  set w := X ^ (1 / 40 : ℝ) with hw
  have hw1 : 1 ≤ w := one_le_rpow hX.le (by norm_num)
  have hw0 : 0 < w := by linarith
  have eY : X ^ (1 / 4 : ℝ) = w ^ 10 := by
    rw [hw, ← rpow_natCast, ← rpow_mul hX0.le]; norm_num
  have e3 : X ^ (3 / 10 : ℝ) = w ^ 12 := by
    rw [hw, ← rpow_natCast, ← rpow_mul hX0.le]; norm_num
  have einv : X ^ (-(1 / 40) : ℝ) = w⁻¹ := by rw [rpow_neg hX0.le]
  rw [eY, einv]
  rw [e3] at hXH
  have hsY : √(w ^ 10) = w ^ 5 := by
    rw [show w ^ 10 = (w ^ 5) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsY]
  have hH0 : 0 ≤ H := le_trans (by positivity) hXH
  have hsH : w ^ 6 / 2 ≤ √H := by
    rw [Real.le_sqrt (by positivity) hH0]
    have : (w ^ 6 / 2) ^ 2 = w ^ 12 / 4 := by ring
    rw [this]
    have : 0 ≤ w ^ 12 := by positivity
    linarith
  have hsq : √H * √H = H := Real.mul_self_sqrt hH0
  have hw11 : w ^ 11 ≤ w ^ 12 := pow_le_pow_right₀ hw1 (by norm_num)
  have key : 2 * √H * w ^ 6 + w ^ 11 ≤ 6 * H := by
    have h1 : 2 * √H * w ^ 6 ≤ 2 * √H * (2 * √H) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  rw [le_mul_inv_iff₀ hw0]
  have e : (2 * √H * w ^ 5 + w ^ 10) * w = 2 * √H * w ^ 6 + w ^ 11 := by ring
  rw [e]
  exact key

namespace Data

variable (D : Data)

theorem Jp_regionA (hL : 1 ≤ D.L) (I : Idx) (z : Fin 2 → ℂ) {Cb ε σ : ℝ}
    (hb : ShortB D.b Cb ε) (hCb : 0 ≤ Cb) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 1 / 10) (hX : 1 < D.X I) (hH : 0 < D.H I) (hHX : D.H I ≤ D.X I)
    (hXH : D.X I ^ (3 / 10 : ℝ) / 2 ≤ D.H I) (hYH : D.X I ^ (1 / 4 : ℝ) ≤ D.H I)
    (hinv : ∀ r r', |(gram 2 (D.X I) (D.H I))⁻¹ r r'| ≤ gramK) :
    ∫⁻ x in Ico (D.L : ℝ) (D.X I ^ (1 / 4 : ℝ)), ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ)) ≤
      ENNReal.ofReal (1728 * gramK * Cb * D.X I ^ (-(3 * σ / 16)) * Real.log (D.X I) * ‖z‖) := by
  set X := D.X I with hXd
  set H := D.H I with hHd
  set Y := X ^ (1 / 4 : ℝ) with hYd
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := rpow_pos_of_pos hX0 _
  have hK : 0 ≤ gramK := by unfold gramK; norm_num
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX.le
  have hP1 : 0 ≤ Real.log X / H := div_nonneg hlog0 hH.le
  have hXε : 0 ≤ X ^ ε := rpow_nonneg hX0.le _
  set A1 := 288 * gramK * Cb * ‖z‖ * X ^ ε * (Real.log X / H) with hA1
  have hA10 : 0 ≤ A1 := by positivity
  have hpt : ∀ x ∈ Ico (D.L : ℝ) Y, ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ)) ≤
      ENNReal.ofReal (A1 * √H * x ^ (-(1 / 2) : ℝ) + A1) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hx1 : 1 ≤ x := le_trans (by exact_mod_cast hL) hx.1
    have hx0 : 0 < x := by linarith
    have hxH : x ≤ H := hx.2.le.trans hYH
    have hJ := D.Jp_le I z hb hCb hε0 hX hH hHX hinv hx.1 hx1
    have hσ1 : x ^ (-σ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h3 : 3 + x / H ≤ 4 := by
      have : x / H ≤ 1 := by rw [div_le_one hH]; exact hxH
      linarith
    have h12 : (12 * X) ^ ε ≤ 12 * X ^ ε := by
      rw [mul_rpow (by norm_num) hX0.le]
      have : (12 : ℝ) ^ ε ≤ 12 := by
        calc (12 : ℝ) ^ ε ≤ 12 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 12 := rpow_one 12
      exact mul_le_mul_of_nonneg_right this hXε
    have hsq := sqrt_div_le hH.le hx0
    have hQ : 2 * gramK * ‖z‖ * (3 + x / H) ≤ 2 * gramK * ‖z‖ * 4 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have hR : 3 * Cb * (12 * X) ^ ε * √(H / x + 1) ≤
        3 * Cb * (12 * X ^ ε) * (√H * x ^ (-(1 / 2) : ℝ) + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h12 (by positivity)) hsq (Real.sqrt_nonneg _)
        (by positivity)
    calc ‖D.Jp I z x‖ * x ^ (-σ) ≤ ‖D.Jp I z x‖ := mul_le_of_le_one_right (norm_nonneg _) hσ1
      _ ≤ Real.log X / H * (2 * gramK * ‖z‖ * (3 + x / H)) *
            (3 * Cb * (12 * X) ^ ε * √(H / x + 1)) := hJ
      _ ≤ Real.log X / H * (2 * gramK * ‖z‖ * 4) *
            (3 * Cb * (12 * X ^ ε) * (√H * x ^ (-(1 / 2) : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ hP1) hR (by positivity) (by positivity)
      _ = A1 * √H * x ^ (-(1 / 2) : ℝ) + A1 := by rw [hA1]; ring
  have hsub : Ico (D.L : ℝ) Y ⊆ Ioo 0 Y := fun x hx =>
    ⟨lt_of_lt_of_le (by exact_mod_cast hL) hx.1, hx.2⟩
  have hint := lint_half (a := A1 * √H) (c := A1) (by positivity) hA10 hY0
  have harith := regA_arith hX hXH
  refine (setLIntegral_mono' measurableSet_Ico hpt).trans
    ((lintegral_mono_set hsub).trans (hint.trans (ENNReal.ofReal_le_ofReal ?_)))
  have hexp : X ^ ε * X ^ (-(1 / 40) : ℝ) ≤ X ^ (-(3 * σ / 16)) := by
    rw [← rpow_add hX0]
    exact rpow_le_rpow_of_exponent_le hX.le (by linarith)
  have e1 : 2 * (A1 * √H) * √Y + A1 * Y =
      288 * gramK * Cb * ‖z‖ * X ^ ε * Real.log X * ((2 * √H * √Y + Y) / H) := by
    rw [hA1]; field_simp
  rw [e1]
  have h2 : (2 * √H * √Y + Y) / H ≤ 6 * X ^ (-(1 / 40) : ℝ) := by
    rw [div_le_iff₀ hH]; linarith
  have hc : 0 ≤ 288 * gramK * Cb * ‖z‖ * X ^ ε * Real.log X := by positivity
  calc 288 * gramK * Cb * ‖z‖ * X ^ ε * Real.log X * ((2 * √H * √Y + Y) / H)
      ≤ 288 * gramK * Cb * ‖z‖ * X ^ ε * Real.log X * (6 * X ^ (-(1 / 40) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hc
    _ = 1728 * gramK * Cb * ‖z‖ * Real.log X * (X ^ ε * X ^ (-(1 / 40) : ℝ)) := by ring
    _ ≤ 1728 * gramK * Cb * ‖z‖ * Real.log X * X ^ (-(3 * σ / 16)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 1728 * gramK * Cb * X ^ (-(3 * σ / 16)) * Real.log X * ‖z‖ := by ring

end Data

end Selberg.Interpolation
