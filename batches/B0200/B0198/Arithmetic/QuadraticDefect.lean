module

public import B0198.Arithmetic.UnramifiedSquareClass

public section

namespace B0198.Arithmetic

variable {k : Type*} [NormedField k] [IsUltrametricDist k] [CharZero k]

omit [CharZero k] in
theorem exists_quadratic_defect [ProperSpace k] (a : k) (ha : ‖a‖ = 1) (hn : ¬ IsSquare a) :
    ∃ x d : k, ‖x‖ = 1 ∧ a = x ^ 2 * (1 + d) ∧ ‖d‖ ≤ 1 ∧ ‖(2 : k) ^ 2‖ ≤ ‖d‖ ∧
      ∀ y : k, ‖d‖ ≤ ‖y ^ 2 - (1 + d)‖ := by
  obtain ⟨x, hx, hm⟩ := (isCompact_sphere (0 : k) 1).exists_isMinOn
    ⟨1, by simp⟩ (show ContinuousOn (fun x => ‖x ^ 2 - a‖) _ by fun_prop)
  rw [Metric.mem_sphere, dist_zero_right] at hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  let d := a / x ^ 2 - 1
  have hd : 1 + d = a / x ^ 2 := by simp [d]
  have he : a = x ^ 2 * (1 + d) := by rw [hd]; field_simp
  have ht : ‖d‖ = ‖x ^ 2 - a‖ := by
    unfold d
    rw [div_sub_one (pow_ne_zero _ hx0), norm_div, norm_pow, hx, one_pow, div_one, norm_sub_rev]
  have hl : ‖d‖ ≤ 1 := by
    rw [ht]
    exact (norm_sub_le_max _ _).trans (by simp [ha, hx])
  refine ⟨x, d, hx, he, hl, ?_, ?_⟩
  · by_contra! h
    obtain ⟨t, h'⟩ := isSquare_of_norm_sub_one (a / x ^ 2) h
    exact hn ⟨x * t, by rw [he, hd, h']; ring⟩
  · intro y
    have e : ‖y ^ 2 - (1 + d)‖ = ‖(x * y) ^ 2 - a‖ := by
      conv_rhs => rw [he, mul_pow, ← mul_sub, norm_mul, norm_pow, hx, one_pow, one_mul]
    rw [e]
    rcases lt_trichotomy ‖x * y‖ 1 with h | h | h
    · rw [norm_sub_of_gt (y := a) (by rw [norm_pow, ha]; nlinarith [norm_nonneg (x * y)]),
        ha]
      exact hl
    · rw [ht]
      exact hm (by simpa using h)
    · rw [norm_sub_of_lt (y := a) (by rw [norm_pow, ha]; nlinarith), norm_pow]
      exact hl.trans (one_le_pow₀ h.le)

omit [IsUltrametricDist k] in
theorem defect_polynomial (d : k) (hd : ‖d‖ = ‖(2 : k) ^ 2‖)
    (hm : ∀ y : k, ‖d‖ ≤ ‖y ^ 2 - (1 + d)‖) :
    ∀ t : k, ‖t‖ ≤ 1 → 1 ≤ ‖t ^ 2 + t - d / 2 ^ 2‖ := by
  intro t _
  have h := hm (1 + 2 * t)
  rw [hd, show (1 + 2 * t) ^ 2 - (1 + d) = 2 ^ 2 * (t ^ 2 + t - d / 2 ^ 2) by
    field_simp; ring, norm_mul] at h
  exact one_le_of_le_mul_left₀ (norm_pos_iff.mpr (by norm_num : (2 : k) ^ 2 ≠ 0)) h

omit [CharZero k] in
theorem defect_not_square_norm (d : k) (hd : ‖(2 : k) ^ 2‖ < ‖d‖)
    (hm : ∀ y : k, ‖d‖ ≤ ‖y ^ 2 - (1 + d)‖)
    (hr : ∀ a : k, ‖a‖ ≤ 1 → ∃ t : k, ‖t‖ ≤ 1 ∧ ‖a - t ^ 2‖ < 1) :
    ∀ x : k, ‖d‖ ≠ ‖x‖ ^ 2 := by
  intro x hx
  rw [norm_pow, hx] at hd
  have ht : ‖(2 : k)‖ < ‖x‖ := by nlinarith [norm_nonneg x, norm_nonneg (2 : k)]
  have hp := (norm_nonneg _).trans_lt ht
  have h0 := norm_pos_iff.mp hp
  obtain ⟨t, h₁, h₂⟩ := hr (d / x ^ 2) (by
    rw [norm_div, norm_pow, hx, div_self (by positivity)])
  have he : ‖(x * t) ^ 2 - d‖ < ‖d‖ := by
    rw [show d / x ^ 2 - t ^ 2 = (d - (x * t) ^ 2) / x ^ 2 by field_simp,
      norm_div, norm_pow, div_lt_one (by positivity), norm_sub_rev] at h₂
    rw [hx]; exact h₂
  have hl : ‖2 * (x * t)‖ < ‖d‖ := by
    rw [norm_mul, norm_mul, hx, sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le h₁)
      (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right ht hp)
  apply (hm (1 + x * t)).not_gt
  rw [show (1 + x * t) ^ 2 - (1 + d) = (x * t) ^ 2 - d + 2 * (x * t) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt he hl)

end B0198.Arithmetic
