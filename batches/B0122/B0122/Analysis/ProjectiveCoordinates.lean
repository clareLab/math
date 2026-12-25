module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0122

theorem abs_div_sub_div_le {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') :
    |a / (1 + a + b) - a' / (1 + a' + b')| ≤ |a - a'| + |b - b'| := by
  have hd : 0 < 1 + a + b := by linarith
  have hd' : 0 < 1 + a' + b' := by linarith
  rw [div_sub_div _ _ hd.ne' hd'.ne', abs_div, abs_of_pos (mul_pos hd hd'),
    div_le_iff₀ (mul_pos hd hd')]
  have e : a * (1 + a' + b') - (1 + a + b) * a' = (a - a') * (1 + b) + a * (b' - b) := by ring
  rw [e]
  have h1 : |(a - a') * (1 + b) + a * (b' - b)| ≤ |a - a'| * (1 + b) + a * |b - b'| := by
    calc |(a - a') * (1 + b) + a * (b' - b)| ≤ |(a - a') * (1 + b)| + |a * (b' - b)| :=
          abs_add_le _ _
      _ = |a - a'| * (1 + b) + a * |b - b'| := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + b), abs_of_nonneg ha,
            abs_sub_comm b' b]
  have h2 : 0 ≤ |a - a'| := abs_nonneg _
  have h3 : 0 ≤ |b - b'| := abs_nonneg _
  have h4 : |a - a'| * (1 + b) + a * |b - b'| ≤ (|a - a'| + |b - b'|) * (1 + a + b) := by
    nlinarith
  have h5 : (|a - a'| + |b - b'|) * (1 + a + b) ≤
      (|a - a'| + |b - b'|) * ((1 + a + b) * (1 + a' + b')) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  linarith

theorem abs_div_sub_div_le' {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') :
    |b / (1 + a + b) - b' / (1 + a' + b')| ≤ |a - a'| + |b - b'| := by
  have h := abs_div_sub_div_le hb ha hb' ha'
  rw [show 1 + b + a = 1 + a + b by ring, show 1 + b' + a' = 1 + a' + b' by ring] at h
  linarith

theorem sub_eq_of_projective (a b a' b' : ℝ) (hd : 0 < 1 + a + b) (hd' : 0 < 1 + a' + b') :
    a - a' = (1 + a + b) * (1 + a' + b') *
      ((a / (1 + a + b) - a' / (1 + a' + b')) * (1 - b / (1 + a + b)) +
        a / (1 + a + b) * (b / (1 + a + b) - b' / (1 + a' + b'))) := by
  field_simp
  ring

theorem abs_sub_le_of_projective {a b a' b' δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b')
    (h₁ : |a / (1 + a + b) - a' / (1 + a' + b')| ≤ δ)
    (h₂ : |b / (1 + a + b) - b' / (1 + a' + b')| ≤ δ) :
    |a - a'| ≤ 2 * δ * ((1 + a + b) * (1 + a' + b')) := by
  have hd : 0 < 1 + a + b := by linarith
  have hd' : 0 < 1 + a' + b' := by linarith
  rw [sub_eq_of_projective a b a' b' hd hd', abs_mul, abs_of_pos (mul_pos hd hd'),
    mul_comm ((1 + a + b) * (1 + a' + b'))]
  apply mul_le_mul_of_nonneg_right _ (mul_pos hd hd').le
  have hp1 : 0 ≤ a / (1 + a + b) := div_nonneg ha hd.le
  have hp1' : a / (1 + a + b) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hq0 : 0 ≤ 1 - b / (1 + a + b) := by
    have : b / (1 + a + b) ≤ 1 := (div_le_one hd).mpr (by linarith)
    linarith
  have hq1 : 1 - b / (1 + a + b) ≤ 1 := by
    have : 0 ≤ b / (1 + a + b) := div_nonneg hb hd.le
    linarith
  calc |(a / (1 + a + b) - a' / (1 + a' + b')) * (1 - b / (1 + a + b)) +
        a / (1 + a + b) * (b / (1 + a + b) - b' / (1 + a' + b'))|
      ≤ |a / (1 + a + b) - a' / (1 + a' + b')| * (1 - b / (1 + a + b)) +
        a / (1 + a + b) * |b / (1 + a + b) - b' / (1 + a' + b')| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hp1]
    _ ≤ 2 * δ := by
        have hx := abs_nonneg (a / (1 + a + b) - a' / (1 + a' + b'))
        have hy := abs_nonneg (b / (1 + a + b) - b' / (1 + a' + b'))
        nlinarith [mul_nonneg hx (sub_nonneg.mpr hq1), mul_nonneg hy (sub_nonneg.mpr hp1')]

theorem exponent_identity (κ p₁ p₂ y₁ y₂ : ℝ) :
    κ * (1 / 10 + (y₁ ^ 2 + y₂ ^ 2) / 20) + p₁ * (κ * (1 / 5 - y₁ / 10)) +
        p₂ * (κ * (1 / 5 - y₂ / 10)) =
      κ * (1 / 10 + (p₁ + p₂) / 5 - (p₁ ^ 2 + p₂ ^ 2) / 20) +
        κ * ((p₁ - y₁) ^ 2 + (p₂ - y₂) ^ 2) / 20 := by
  ring

end B0122
