module

public import B0178.Representation.Prism

@[expose] public section

open B0178

namespace B0181

variable {K : Type} [Field K]

theorem slope_addition (R S T X Y Z : Fin 3 → K) (hr : R 0 ≠ 0) (hs : S 0 ≠ 0)
    (ht : T 0 ≠ 0) (ha : R 1 ≠ 0) (hx : X 1 ≠ 0) (hy : Y 1 ≠ 0) (hz : Z 1 ≠ 0)
    (hy₀ : Y 0 = 0)
    (h₁ : detThree ![1, 0, 0] R X = 0)
    (h₂ : detThree ![1, 0, 0] S Z = 0)
    (h₃ : detThree R S ![0, 0, 1] = 0)
    (h₄ : detThree ![1, 0, 0] T ![0, 0, 1] = 0)
    (h₅ : detThree R T ![0, 1, 0] = 0)
    (h₆ : detThree S T Y = 0) : Z 2 / Z 1 = X 2 / X 1 + Y 2 / Y 1 := by
  have ht₁ : T 1 = 0 := by simpa [detThree_eq] using h₄
  simp [detThree_eq, ht₁, hy₀] at h₁ h₂ h₃ h₅ h₆
  have hR : R 2 = R 1 * (X 2 / X 1) := by
    field_simp
    linear_combination -h₁
  have hS : S 2 = S 1 * (Z 2 / Z 1) := by
    field_simp
    linear_combination -h₂
  have hA : S 1 = R 1 * S 0 / R 0 := by
    field_simp
    linear_combination h₃
  have hT : T 2 = R 2 * T 0 / R 0 := by
    field_simp
    linear_combination -h₅
  rw [hS, hA, hT, hR] at h₆
  field_simp at h₆ ⊢
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hs ha) ht)
  linear_combination h₆

end B0181
