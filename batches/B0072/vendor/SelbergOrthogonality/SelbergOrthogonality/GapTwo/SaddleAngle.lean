module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section
open Real

namespace Selberg.GapTwo

theorem exp_neg_le_inv {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (1 + x)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])

theorem kp_angle_log {d κ : ℝ} (hd : 0 < d) (hdκ : 1 < d * κ) :
    ∃ φ₁ : ℝ, 0 < φ₁ ∧ φ₁ ≤ 1 / 2 ∧ ∀ φ : ℝ, 0 < φ → φ ≤ φ₁ →
      0 < Real.sin (φ / d) - 1 / (d * κ) * Real.exp (-((κ - 1 / d) * φ)) * Real.sin (κ * φ) ∧
      0 < 1 / (d * κ) * Real.sin (κ * φ) - Real.exp (-((κ - 1 / d) * φ)) * Real.sin (φ / d) := by
  have hκ : 0 < κ := by
    by_contra h; push Not at h; nlinarith
  set β := κ - 1 / d
  have hβ : 0 < β := by
    have : 1 / d < κ := by rw [div_lt_iff₀ hd]; linarith
    unfold β; linarith
  set φ₁ := min (1 / 2) (min (6 * β * d ^ 2 / (5 + β) / 2) (6 * β / (κ ^ 2 * (1 + β)) / 2))
  have hφ₁ : 0 < φ₁ := by unfold φ₁; positivity
  refine ⟨φ₁, hφ₁, min_le_left _ _, fun φ h0 h1 => ⟨?_, ?_⟩⟩
  · have hφ2 : φ ≤ 1 / 2 := h1.trans (min_le_left _ _)
    have hφ3 : φ ≤ 6 * β * d ^ 2 / (5 + β) / 2 :=
      h1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hpow : Real.exp (-(β * φ)) ≤ (1 + 2 * β * φ / 5)⁻¹ :=
      (exp_neg_le_inv (by positivity)).trans
        (inv_anti₀ (by positivity) (by nlinarith [mul_pos hβ h0]))
    have hsk : Real.sin (κ * φ) ≤ κ * φ := Real.sin_le (by positivity)
    have hsd := Real.sin_gt_sub_cube (x := φ / d) (by positivity)
    have hb : 1 / (d * κ) * Real.exp (-(β * φ)) * Real.sin (κ * φ) ≤
        1 / (d * κ) * (1 + 2 * β * φ / 5)⁻¹ * (κ * φ) := by
      rcases le_or_gt 0 (Real.sin (κ * φ)) with hs | hs
      · gcongr
      · have : 1 / (d * κ) * Real.exp (-(β * φ)) * Real.sin (κ * φ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.le
        exact this.trans (by positivity)
    have key : 1 / (d * κ) * (1 + 2 * β * φ / 5)⁻¹ * (κ * φ) <
        φ / d - (φ / d) ^ 3 / 4 := by
      have e1 : 1 / (d * κ) * (1 + 2 * β * φ / 5)⁻¹ * (κ * φ) =
          φ / d * (1 + 2 * β * φ / 5)⁻¹ := by
        field_simp
      rw [e1]
      have hq : 0 < 1 + 2 * β * φ / 5 := by positivity
      rw [show φ / d - (φ / d) ^ 3 / 4 = φ / d * (1 - φ ^ 2 / (4 * d ^ 2)) by ring]
      apply mul_lt_mul_of_pos_left _ (by positivity)
      rw [inv_lt_iff_one_lt_mul₀ hq]
      have hφd : φ ^ 2 / (4 * d ^ 2) ≤ φ * β * 3 / (5 + β) / 4 := by
        calc φ ^ 2 / (4 * d ^ 2) = φ * (φ / (4 * d ^ 2)) := by ring
          _ ≤ φ * ((6 * β * d ^ 2 / (5 + β) / 2) / (4 * d ^ 2)) := by gcongr
          _ = φ * β * 3 / (5 + β) / 4 := by field_simp; ring
      have h5 : φ * β * 3 / (5 + β) / 4 < 2 * β * φ / 5 / (1 + 2 * β * φ / 5) := by
        rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        have hbp : 0 < β * φ := mul_pos hβ h0
        have hlt : 3 * (1 + 2 * β * φ / 5) < (5 + β) * 4 * 2 / 5 := by nlinarith
        nlinarith
      have h7 : φ ^ 2 / (4 * d ^ 2) * (1 + 2 * β * φ / 5) < 2 * β * φ / 5 := by
        have := (lt_div_iff₀ hq).mp (hφd.trans_lt h5)
        linarith
      nlinarith [h7]
    have hcube : φ / d - (φ / d) ^ 3 / 4 ≤ Real.sin (φ / d) := by
      have : 0 ≤ (φ / d) ^ 3 := by positivity
      linarith
    have e2 : -((κ - 1 / d) * φ) = -(β * φ) := rfl
    rw [e2]
    linarith
  · have hφ2 : φ ≤ 1 / 2 := h1.trans (min_le_left _ _)
    have hφ4 : φ ≤ 6 * β / (κ ^ 2 * (1 + β)) / 2 :=
      h1.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpow : Real.exp (-(β * φ)) ≤ (1 + β * φ)⁻¹ := exp_neg_le_inv (by positivity)
    have hsd : Real.sin (φ / d) ≤ φ / d := Real.sin_le (by positivity)
    have hsk := Real.sin_gt_sub_cube (x := κ * φ) (by positivity)
    have hb : Real.exp (-(β * φ)) * Real.sin (φ / d) ≤ (1 + β * φ)⁻¹ * (φ / d) := by
      rcases le_or_gt 0 (Real.sin (φ / d)) with hs | hs
      · exact mul_le_mul hpow hsd hs (by positivity)
      · have : Real.exp (-(β * φ)) * Real.sin (φ / d) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hs.le
        exact this.trans (by positivity)
    have key : (1 + β * φ)⁻¹ * (φ / d) < 1 / (d * κ) * (κ * φ - (κ * φ) ^ 3 / 4) := by
      have e1 : 1 / (d * κ) * (κ * φ - (κ * φ) ^ 3 / 4) = φ / d * (1 - κ ^ 2 * φ ^ 2 / 4) := by
        field_simp
      rw [e1, mul_comm]
      apply mul_lt_mul_of_pos_left _ (by positivity)
      have hq : 0 < 1 + β * φ := by positivity
      rw [inv_lt_iff_one_lt_mul₀ hq]
      have hκφ : κ ^ 2 * φ ^ 2 / 4 * (1 + β * φ) < β * φ := by
        have h3 : φ * (κ ^ 2 * (1 + β)) ≤ 3 * β := by
          rw [div_div, le_div_iff₀ (by positivity)] at hφ4; nlinarith
        have h4 : β * φ ≤ β := by nlinarith
        calc κ ^ 2 * φ ^ 2 / 4 * (1 + β * φ) ≤ κ ^ 2 * φ ^ 2 / 4 * (1 + β) := by gcongr
          _ = φ / 4 * (φ * (κ ^ 2 * (1 + β))) := by ring
          _ ≤ φ / 4 * (3 * β) := by gcongr
          _ < β * φ := by nlinarith [mul_pos hβ h0]
      nlinarith
    have hcube : κ * φ - (κ * φ) ^ 3 / 4 ≤ Real.sin (κ * φ) := by
      have : 0 ≤ (κ * φ) ^ 3 := by positivity
      linarith
    have : 1 / (d * κ) * (κ * φ - (κ * φ) ^ 3 / 4) ≤ 1 / (d * κ) * Real.sin (κ * φ) := by
      gcongr
    have e2 : -((κ - 1 / d) * φ) = -(β * φ) := rfl
    rw [e2]
    linarith

end Selberg.GapTwo
