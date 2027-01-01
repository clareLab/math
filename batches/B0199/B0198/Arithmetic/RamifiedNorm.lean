module

public import B0198.Arithmetic.QuadraticDefect

public section

namespace B0198.Arithmetic

variable {k : Type*} [NormedField k] [IsUltrametricDist k]

theorem norm_sub_of_ne (x y : k) (h : ‖x‖ ≠ ‖y‖) : ‖x - y‖ = max ‖x‖ ‖y‖ := by
  rcases h.lt_or_gt with hl | hl
  · rw [norm_sub_of_gt hl, max_eq_right hl.le]
  · rw [norm_sub_of_lt hl, max_eq_left hl.le]

theorem norm_ramified_bounds (u w t c : k) (hc : ‖c‖ ≤ 1)
    (hu : ‖u‖ ^ 2 ≤ ‖w‖) (hw : ‖w‖ ≠ 0 → ‖u‖ ^ 2 < ‖w‖)
    (hv : ‖w‖ ≠ 0 → ∀ z : k, ‖w‖ ≠ ‖z‖ ^ 2)
    (v : k) (hl : ‖v‖ ^ 2 ≤ ‖w‖)
    (he : w - t ^ 2 = c + t + u * t - v) :
    ‖w‖ < 1 ∧ ‖t‖ ≤ 1 := by
  let M := max ‖w‖ (‖t‖ ^ 2)
  have hm : M ≤ 1 := by
    by_contra! hh
    have h₁ : ‖w‖ ≤ M := le_max_left _ _
    have h₂ : ‖t‖ ^ 2 ≤ M := le_max_right _ _
    have h₃ : ‖t‖ < M := by nlinarith
    have h₄ : ‖v‖ < M := by nlinarith
    have h₅ : ‖u * t‖ < M := by
      rw [norm_mul]
      by_cases h : ‖w‖ = 0
      · rw [show ‖u‖ = 0 by nlinarith, zero_mul]; linarith
      nlinarith [hw h, sq_nonneg (‖u‖ - ‖t‖)]
    have hn : ‖w‖ ≠ ‖t ^ 2‖ := by
      rw [norm_pow]
      intro h
      have hh' : 1 < ‖w‖ := by simpa [M, ← h] using hh
      exact hv (by linarith) t h
    have hm' : ‖w - t ^ 2‖ = M := by rw [norm_sub_of_ne _ _ hn, norm_pow]
    apply hm'.not_lt
    rw [he]
    exact (norm_sub_le_max _ _).trans_lt (max_lt
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
        ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hc.trans_lt hh) h₃)) h₅)) h₄)
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hm
  refine ⟨lt_of_le_of_ne h₁ ?_, by nlinarith⟩
  intro h
  exact hv (by rw [h]; norm_num) 1 (by simp [h])

theorem ramified_obstruction (u w t c v : k) (hc : ‖c‖ ≤ 1)
    (hp : ∀ s : k, ‖s‖ ≤ 1 → 1 ≤ ‖s ^ 2 + s - c‖)
    (hu : ‖u‖ ^ 2 ≤ ‖w‖) (hw : ‖w‖ ≠ 0 → ‖u‖ ^ 2 < ‖w‖)
    (hv : ‖w‖ ≠ 0 → ∀ z : k, ‖w‖ ≠ ‖z‖ ^ 2)
    (hl : ‖v‖ ^ 2 ≤ ‖w‖) (he : w - t ^ 2 = -c + t + u * t - v) : False := by
  obtain ⟨h₁, h₂⟩ := norm_ramified_bounds u w t (-c) (by rwa [norm_neg])
    hu hw hv v hl he
  apply (hp t h₂).not_gt
  rw [show t ^ 2 + t - c = -(u * t - v - w) by linear_combination -he, norm_neg]
  refine (norm_sub_le_max _ _).trans_lt (max_lt
    ((norm_sub_le_max _ _).trans_lt (max_lt ?_ (by nlinarith))) h₁)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) h₂).trans_lt (by nlinarith)

end B0198.Arithmetic
