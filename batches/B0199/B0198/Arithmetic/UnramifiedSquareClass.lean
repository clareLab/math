module

public import B0198.Arithmetic.ResiduePolynomial
public import B0198.Arithmetic.QuadraticReciprocity
public import B0198.Arithmetic.SquareCongruence

public section

namespace B0198.Arithmetic

variable {k : Type*} [NormedField k] [IsUltrametricDist k]

theorem norm_sub_le_max (x y : k) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_add_of_lt {x y : k} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl h.le)) ?_
  have he := norm_sub_le_max (x + y) y
  rw [add_sub_cancel_right] at he
  exact (le_max_iff.mp he).resolve_right h.not_ge

theorem norm_sub_of_lt {x y : k} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]
  exact norm_add_of_lt (by rwa [norm_neg])

theorem norm_sub_of_gt {x y : k} (h : ‖x‖ < ‖y‖) : ‖x - y‖ = ‖y‖ := by
  rw [norm_sub_rev]
  exact norm_sub_of_lt h

theorem norm_two_le : ‖(2 : k)‖ ≤ 1 := by
  simpa [one_add_one_eq_two] using IsUltrametricDist.norm_add_le_max (1 : k) 1

theorem norm_polynomial (c : k) (hc : ‖c‖ ≤ 1)
    (h : ∀ t : k, ‖t‖ ≤ 1 → 1 ≤ ‖t ^ 2 + t - c‖) (x y : k) :
    ‖x ^ 2 + x * y - c * y ^ 2‖ = max ‖x‖ ‖y‖ ^ 2 := by
  rcases lt_or_ge ‖y‖ ‖x‖ with hl | hl
  · have hx : 0 < ‖x‖ := (norm_nonneg _).trans_lt hl
    have hu : ‖x * y - c * y ^ 2‖ < ‖x ^ 2‖ := by
      refine (norm_sub_le_max _ _).trans_lt ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      exact max_lt (by nlinarith) ((mul_le_of_le_one_left (sq_nonneg _) hc).trans_lt
        (by nlinarith [norm_nonneg y]))
    rw [add_sub_assoc, norm_add_of_lt hu, max_eq_left hl.le, norm_pow]
  by_cases hy : y = 0
  · simp [hy, norm_nonneg]
  have hp := norm_pos_iff.mpr hy
  have he : ‖x / y‖ ≤ 1 := by rw [norm_div, div_le_one hp]; exact hl
  have hu : ‖(x / y) ^ 2 + x / y - c‖ ≤ 1 := by
    refine (norm_sub_le_max _ _).trans (max_le ?_ hc)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) he) he)
  rw [show x ^ 2 + x * y - c * y ^ 2 = ((x / y) ^ 2 + x / y - c) * y ^ 2 by
    field_simp, norm_mul, le_antisymm hu (h _ he), one_mul, norm_pow, max_eq_right hl]

theorem norm_quadraticForm (c : k) (hc : ‖c‖ ≤ 1)
    (h : ∀ t : k, ‖t‖ ≤ 1 → 1 ≤ ‖t ^ 2 + t - c‖) (x y : k) :
    ‖x ^ 2 - (1 + 2 ^ 2 * c) * y ^ 2‖ = max ‖x - y‖ ‖2 * y‖ ^ 2 := by
  rw [← norm_polynomial c hc h (x - y) (2 * y)]
  congr 1
  ring

theorem nonNorm_of_odd (c : k) (hc : ‖c‖ ≤ 1)
    (h : ∀ t : k, ‖t‖ ≤ 1 → 1 ≤ ‖t ^ 2 + t - c‖)
    {b : k} (hb : ∀ z : k, ‖b‖ ≠ ‖z‖ ^ 2) :
    ¬ quadraticNorm (1 + 2 ^ 2 * c) b := by
  rintro ⟨x, y, he⟩
  have e := norm_quadraticForm c hc h x y
  rw [← he] at e
  rcases max_choice ‖x - y‖ ‖2 * y‖ with h | h <;> rw [h] at e <;> exact hb _ e

end B0198.Arithmetic
