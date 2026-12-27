module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0172

theorem sum_sq_le_of_det_nonneg {h₁ h₂ h₃ H₁₂ H₁₃ H₂₃ M : ℝ} (h1 : 0 ≤ h₁) (h2 : 0 ≤ h₂)
    (h3 : 0 ≤ h₃) (hp : H₁₂ * H₁₃ * H₂₃ ≤ 0) (c12 : H₁₂ ^ 2 ≤ h₁ * h₂)
    (c13 : H₁₃ ^ 2 ≤ h₁ * h₃) (c23 : H₂₃ ^ 2 ≤ h₂ * h₃)
    (hdet : 0 ≤ h₁ * h₂ * h₃ + 2 * H₁₂ * H₁₃ * H₂₃ - h₁ * H₂₃ ^ 2 - h₂ * H₁₃ ^ 2 - h₃ * H₁₂ ^ 2)
    (hM12 : h₁ * h₂ ≤ M) (hM13 : h₁ * h₃ ≤ M) (hM23 : h₂ * h₃ ≤ M) :
    H₁₂ ^ 2 + H₁₃ ^ 2 + H₂₃ ^ 2 ≤ M := by
  have hd : h₁ * H₂₃ ^ 2 + h₂ * H₁₃ ^ 2 + h₃ * H₁₂ ^ 2 ≤ h₁ * h₂ * h₃ := by linarith
  rcases eq_or_lt_of_le h1 with e1 | p1
  · rw [← e1] at c12 c13
    nlinarith [sq_nonneg H₁₂, sq_nonneg H₁₃]
  rcases eq_or_lt_of_le h2 with e2 | p2
  · rw [← e2] at c12 c23
    nlinarith [sq_nonneg H₁₂, sq_nonneg H₂₃]
  rcases eq_or_lt_of_le h3 with e3 | p3
  · rw [← e3] at c13 c23
    nlinarith [sq_nonneg H₁₃, sq_nonneg H₂₃]
  have hP : 0 < h₁ * h₂ * h₃ := by positivity
  have k1 := mul_le_mul_of_nonneg_right hM12 (mul_nonneg h3 (sq_nonneg H₁₂))
  have k2 := mul_le_mul_of_nonneg_right hM13 (mul_nonneg h2 (sq_nonneg H₁₃))
  have k3 := mul_le_mul_of_nonneg_right hM23 (mul_nonneg h1 (sq_nonneg H₂₃))
  have hM0 : 0 ≤ M := le_trans (by positivity) hM12
  have k4 := mul_le_mul_of_nonneg_left hd hM0
  refine le_of_mul_le_mul_left ?_ hP
  nlinarith

theorem mul_add_le_of_det_nonneg {h₁ h₂ h₃ H₁₂ H₁₃ H₂₃ x₁ x₂ x₃ : ℝ} (h1 : 0 ≤ h₁)
    (h2 : 0 ≤ h₂) (h3 : 0 ≤ h₃) (hp : H₁₂ * H₁₃ * H₂₃ ≤ 0) (c12 : H₁₂ ^ 2 ≤ h₁ * h₂)
    (c13 : H₁₃ ^ 2 ≤ h₁ * h₃) (c23 : H₂₃ ^ 2 ≤ h₂ * h₃)
    (hdet : 0 ≤ h₁ * h₂ * h₃ + 2 * H₁₂ * H₁₃ * H₂₃ - h₁ * H₂₃ ^ 2 - h₂ * H₁₃ ^ 2 - h₃ * H₁₂ ^ 2)
    (hx₃ : 0 ≤ x₃) (hx₃₁ : x₃ ≤ x₁) (hx₃₂ : x₃ ≤ x₂) (hx1 : x₁ ≤ h₁) (hx2 : x₂ ≤ h₂)
    (hx3 : x₃ ≤ h₃) :
    x₃ * (x₁ + x₂) ≤ (h₁ * h₂ - H₁₂ ^ 2) + (h₁ * h₃ - H₁₃ ^ 2) + (h₂ * h₃ - H₂₃ ^ 2) := by
  set M := max (max (h₁ * h₂) (h₁ * h₃)) (h₂ * h₃) with hM
  have hs := sum_sq_le_of_det_nonneg (M := M) h1 h2 h3 hp c12 c13 c23 hdet
    (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hx₁ : 0 ≤ x₁ := le_trans hx₃ hx₃₁
  have hx₂ : 0 ≤ x₂ := le_trans hx₃ hx₃₂
  rcases max_choice (max (h₁ * h₂) (h₁ * h₃)) (h₂ * h₃) with e | e <;> rw [e] at hM
  · rcases max_choice (h₁ * h₂) (h₁ * h₃) with e' | e' <;> rw [e'] at hM
    · have := mul_le_mul hx3 (add_le_add hx1 hx2) (by linarith) h3
      nlinarith
    · have := mul_le_mul hx2 (add_le_add hx1 hx3) (by linarith) h2
      nlinarith [mul_nonneg hx₁ (sub_nonneg.2 hx₃₂)]
  · have := mul_le_mul hx1 (add_le_add hx2 hx3) (by linarith) h1
    nlinarith [mul_nonneg hx₂ (sub_nonneg.2 hx₃₁)]

theorem sum_sq_one_add_mul_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c ≤ 1) :
    (1 + a) ^ 2 * (1 + b) ^ 2 + (1 + a) ^ 2 * (1 + c) ^ 2 + (1 + b) ^ 2 * (1 + c) ^ 2 ≤ 88 / 9 := by
  have key : 88 / 9 - ((1 + a) ^ 2 * (1 + b) ^ 2 + (1 + a) ^ 2 * (1 + c) ^ 2 +
      (1 + b) ^ 2 * (1 + c) ^ 2) =
      4 * (1 - (a + b + c)) + 2 * ((1 - (a + b + c)) * (1 + (a + b + c))) +
        (1 / 3 - (a * b + b * c + c * a)) * (1 / 3 + (a * b + b * c + c * a)) +
        2 * (1 / 3 - (a + b + c) * (a * b + b * c + c * a)) + 6 * (a * b * c) +
        2 * ((a + b + c) * (a * b * c)) := by ring
  have hs0 : 0 ≤ a + b + c := by linarith
  have hq0 : 0 ≤ a * b + b * c + c * a := by positivity
  have hu0 : 0 ≤ a * b * c := by positivity
  have hq3 : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
    have : (a + b + c) ^ 2 - 3 * (a * b + b * c + c * a) =
        ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
    have : 0 ≤ ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by positivity
    linarith
  have hs2 : (a + b + c) ^ 2 ≤ 1 := by nlinarith
  have hq1 : a * b + b * c + c * a ≤ 1 / 3 := by linarith
  have t1 : 0 ≤ (1 - (a + b + c)) * (1 + (a + b + c)) :=
    mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ (1 / 3 - (a * b + b * c + c * a)) * (1 / 3 + (a * b + b * c + c * a)) :=
    mul_nonneg (by linarith) (by linarith)
  have t3 : (a + b + c) * (a * b + b * c + c * a) ≤ a * b + b * c + c * a :=
    mul_le_of_le_one_left hq0 hs
  have t4 : 0 ≤ (a + b + c) * (a * b * c) := mul_nonneg hs0 hu0
  linarith

end B0172
