module

public import B0198.Arithmetic.SmoothDecay
public import B0198.Arithmetic.SmoothSum

public section

namespace B0198.Arithmetic

variable {K : Type*} [Field K] [NumberField K]

theorem rayBound_product (n : ℕ) {A C₀ : ℝ} (ha : 1 ≤ A) (hc : 0 ≤ C₀)
    {χ ψ : RayCharacter K} (hi : idealNorm χ.modulus ≤ A ^ C₀)
    (hj : idealNorm ψ.modulus ≤ A ^ C₀) :
    rayBound n (χ.product ψ) ≤ 2 ^ (10 * (n + 1)) *
      ((absoluteDiscriminant K * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀))) ^ 2 := by
  let D := absoluteDiscriminant K
  let m := 10 * (n + 1)
  have hd : 1 ≤ D := one_le_absoluteDiscriminant K
  have hp := one_pos.trans_le ha
  have hd' := one_pos.trans_le hd
  have he : D * idealNorm (χ.product ψ).modulus ≤ (D * A) ^ (1 + 2 * C₀) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
    have h := RayCharacter.product_modulus_le hp hi hj
    exact mul_le_mul (le_mul_of_one_le_right hd'.le ha)
      (h.trans (Real.rpow_le_rpow hp.le (le_mul_of_one_le_left hp.le hd) (by positivity)))
      (idealNorm_pos _).le (by positivity)
  have hM : 1 ≤ D * A := one_le_mul_of_one_le_of_one_le hd ha
  unfold rayBound
  rw [mul_assoc, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (pow_le_pow_left₀ (mul_pos hd' (idealNorm_pos _)).le he m).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hM
  unfold m
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hc]

theorem rectangle_sqrt {A B c D J L M S : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hc : 0 < c) (hd : 0 < D) (hj : 0 < J) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (h : S ^ 2 ≤ c * B * (c * A * (D * B * L ^ 2) +
      (c * A) ^ 2 * (J * M ^ 2 * Real.sqrt B))) :
    S ≤ (1 + c ^ 2 * D + c ^ 3 * J) * A * B * (L / Real.sqrt A + M / B ^ (1 / 4 : ℝ)) := by
  let C := 1 + c ^ 2 * D + c ^ 3 * J
  have hD : 0 < c ^ 2 * D := by positivity
  have hJ : 0 < c ^ 3 * J := by positivity
  have hC : 1 ≤ C := by unfold C; linarith
  have hC' := one_pos.trans_le hC
  have h1 : c ^ 2 * D ≤ C ^ 2 :=
    (show c ^ 2 * D ≤ C by unfold C; linarith).trans (le_self_pow₀ hC (by decide : 2 ≠ 0))
  have h2 : c ^ 3 * J ≤ C ^ 2 :=
    (show c ^ 3 * J ≤ C by unfold C; linarith).trans (le_self_pow₀ hC (by decide : 2 ≠ 0))
  have he : (B ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt B := by
    rw [← Real.rpow_mul_natCast hb.le, Real.sqrt_eq_rpow]
    norm_num
  have hu : c * B * (c * A * (D * B * L ^ 2)) ≤
      (C * A * B) ^ 2 * (L / Real.sqrt A) ^ 2 := by
    rw [div_pow, Real.sq_sqrt ha.le]
    calc
      _ = c ^ 2 * D * (A * B ^ 2 * L ^ 2) := by ring
      _ ≤ C ^ 2 * (A * B ^ 2 * L ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by field_simp
  have hv : c * B * ((c * A) ^ 2 * (J * M ^ 2 * Real.sqrt B)) ≤
      (C * A * B) ^ 2 * (M / B ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [div_pow, he]
    calc
      _ = c ^ 3 * J * (A ^ 2 * B * M ^ 2 * Real.sqrt B) := by ring
      _ ≤ C ^ 2 * (A ^ 2 * B * M ^ 2 * Real.sqrt B) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by field_simp; rw [Real.sq_sqrt hb.le, mul_comm]
  change S ≤ C * A * B * _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, add_sq, mul_add, mul_add]
  rw [mul_add] at h
  exact h.trans (add_le_add (hu.trans (le_add_of_nonneg_right (by positivity))) hv)

end B0198.Arithmetic
