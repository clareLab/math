module

public import B0198.Arithmetic.RamifiedNorm

public section

namespace B0198.Arithmetic

variable {k : Type*} [NormedField k] [IsUltrametricDist k] [CharZero k]

theorem nonNorm_ramified (d : k) (hd : ‖(2 : k) ^ 2‖ < ‖d‖) (hu : ‖d‖ ≤ 1)
    (hn : ∀ z : k, ‖d‖ ≠ ‖z‖ ^ 2) (c : k) (hc : ‖c‖ ≤ 1)
    (hp : ∀ s : k, ‖s‖ ≤ 1 → 1 ≤ ‖s ^ 2 + s - c‖) :
    ¬ quadraticNorm (1 + d) (1 - 2 ^ 2 * c / d) := by
  rintro ⟨x, y, he⟩
  let u := x - y - 1
  let r := u / 2
  let t := -(d * y / 2)
  let w := d * r ^ 2
  let v := d * r
  have hd0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hd)
  have he' : w - t ^ 2 = -c + t + u * t - v := by
    unfold w v t r u
    have e : 2 ^ 2 * c = (1 - (x ^ 2 - (1 + d) * y ^ 2)) * d :=
      (div_eq_iff hd0).mp (by linear_combination -he)
    linear_combination e / 4
  have hw : ‖w‖ = ‖d‖ * ‖r‖ ^ 2 := by unfold w; rw [norm_mul, norm_pow]
  have hv : ‖v‖ ^ 2 = ‖d‖ * ‖w‖ := by
    unfold v
    rw [norm_mul, hw]
    ring
  have hr : ‖u‖ ^ 2 = ‖(2 : k) ^ 2‖ * ‖r‖ ^ 2 := by
    rw [← norm_pow, ← norm_pow, ← norm_mul, ← mul_pow, show 2 * r = u by unfold r; field_simp]
  have hr0 (h : ‖w‖ ≠ 0) : 0 < ‖r‖ := by
    by_contra! h'
    exact h (by rw [hw, le_antisymm h' (norm_nonneg _), zero_pow (by decide), mul_zero])
  apply ramified_obstruction u w t c v hc hp _ _ _ _ he'
  · rw [hr, hw]
    exact mul_le_mul_of_nonneg_right hd.le (sq_nonneg _)
  · intro h
    rw [hr, hw]
    exact mul_lt_mul_of_pos_right hd (pow_pos (hr0 h) 2)
  · intro h z e
    apply hn (z / r)
    rw [norm_div, div_pow, eq_div_iff (pow_ne_zero _ (hr0 h).ne'), ← hw, e]
  · rw [hv]
    exact mul_le_of_le_one_left (norm_nonneg _) hu

end B0198.Arithmetic
