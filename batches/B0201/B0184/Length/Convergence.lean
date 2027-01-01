module

public import B0184.Length.Gap

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical Filter Topology

namespace Length

variable {ε : ℝ} {m : ℕ}

theorem gap_limit_zero :
    Tendsto normalizedGapLimit (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_small (C := 50)
  filter_upwards [scale_large 0] with ε h
  obtain ⟨hl, hu⟩ := gap_limit_bounds h.1
  have hp : 0 < logScale ε := by linarith [h.1.2.2]
  rw [sub_zero, abs_of_nonneg hl]
  have ht := mul_le_mul_of_nonneg_right hu hp.le
  rwa [show 50 / √(logScale ε) * logScale ε = 50 * √(logScale ε) by
    rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hp).ne', mul_assoc, ← sq,
      Real.sq_sqrt hp.le]] at ht

theorem normalized_convergence (F : ℝ → ℝ)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, |F ε / ε - logScale ε| ≤ 49 * √(logScale ε)) :
    Tendsto (fun ε => F ε / (ε * logScale ε)) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_small (C := 49)
  filter_upwards [h, scale_large 0] with ε hh ht
  have hp : 0 < logScale ε := by linarith [ht.1.2.2]
  conv_lhs => rhs; rw [← abs_of_pos hp]
  rw [← abs_mul, sub_mul, one_mul, ← div_div, div_mul_cancel₀ _ hp.ne']
  exact hh

theorem gap_fixed (hm : 0 < m) :
    Tendsto (fun ε => normalizedGap ε m) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_small (C := 99)
  filter_upwards [scale_large (log m)] with ε h
  have hs := h.2
  have hl : 0 < logScale ε := by linarith [h.1.2.2]
  have hh := gap_uniform h.1 hm
  have h8 := (scale_sqrt h.1).1
  have ht : log m ≤ logScale ε := by nlinarith [Real.sq_sqrt hl.le]
  rw [max_eq_right (sub_nonneg.mpr ((div_le_one hl).mpr ht))] at hh
  have hc := mul_le_mul_of_nonneg_right hh hl.le
  rw [show 98 / √(logScale ε) * logScale ε = 98 * √(logScale ε) by
    rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hl).ne', mul_assoc, ← sq,
      Real.sq_sqrt hl.le]] at hc
  conv_lhs at hc => rhs; rw [← abs_of_pos hl]
  conv_lhs => rhs; rw [← abs_of_pos hl]
  rw [← abs_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hl.ne', abs_le] at hc
  rw [← abs_mul, sub_mul, abs_le]
  have hn := Real.log_nonneg (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m)
  constructor <;> linarith

theorem ratio_limit :
    Tendsto (fun ε => erasureDeficitLimit ε / E (erasure ε)) (𝓝[>] 0) (𝓝 1) := by
  have hE := normalized_convergence (fun ε => E (erasure ε)) (by
    filter_upwards [scale_large 0] with ε h
    exact E_normalized h.1)
  have hV := normalized_convergence erasureDeficitLimit (by
    filter_upwards [scale_large 0] with ε h
    obtain ⟨ha, hb⟩ := limit_bounds h.1
    rw [abs_le]
    constructor <;> linarith [(scale_sqrt h.1).1])
  have ht := hV.div hE one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [scale_large 0] with ε h
  have he := h.1.1
  have hl : 0 < logScale ε := by linarith [h.1.2.2]
  exact div_div_div_cancel_right₀ (by positivity : ε * logScale ε ≠ 0) _ _

end Length

end B0184
