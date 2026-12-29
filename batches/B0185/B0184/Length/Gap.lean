module

public import B0184.Length.Main

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical Filter Topology

namespace Length

variable {ε : ℝ} {m : ℕ}

theorem E_normalized (h : ScaleAtLeastSixtyFour ε) :
    |E (erasure ε) / ε - logScale ε| ≤ 49 * √(logScale ε) := by
  have he := h.1
  have h1 := h.2.1
  have hE := (div_le_iff₀' he).mpr (E_le_binary he h1)
  have hl := M_le_E_add_Tinf (isLaw_erasure he.le h1.le)
  have h' : erasureDeficitLimit ε ≤ E (erasure ε) := by
    unfold erasureDeficitLimit deficitLimit
    linarith
  rw [abs_le]
  constructor <;> linarith [(limit_bounds h).1, (scale_sqrt h).1,
    div_le_div_of_nonneg_right h' he.le]

theorem gap_limit_bounds (h : ScaleAtLeastSixtyFour ε) :
    0 ≤ normalizedGapLimit ε ∧ normalizedGapLimit ε ≤ 50 / √(logScale ε) := by
  have he := h.1
  have h1 := h.2.1
  have hl : 0 < logScale ε := by linarith [h.2.2]
  have hi := M_le_E_add_Tinf (isLaw_erasure he.le h1.le)
  have hb := (le_div_iff₀ he).mp (limit_bounds h).1
  have hs := Real.sqrt_pos.mpr hl
  have hu := E_le_binary he h1
  unfold normalizedGapLimit
  constructor
  · apply div_nonneg _ (by positivity)
    unfold erasureDeficitLimit deficitLimit
    linarith
  rw [div_le_div_iff₀ (by positivity) hs]
  have hh : E (erasure ε) - erasureDeficitLimit ε ≤ ε * (50 * √(logScale ε)) := by
    nlinarith [mul_le_mul_of_nonneg_left (scale_sqrt h).1 he.le]
  have ht := mul_le_mul_of_nonneg_right hh hs.le
  rw [mul_assoc, mul_assoc (50 : ℝ), ← sq, Real.sq_sqrt hl.le] at ht
  linarith

theorem gap_uniform (h : ScaleAtLeastSixtyFour ε) (hm : 0 < m) :
    |normalizedGap ε m - max 0 (1 - log m / logScale ε)| ≤ 98 / √(logScale ε) := by
  have hl : 0 < logScale ε := by linarith [h.2.2]
  have hs := Real.sqrt_pos.mpr hl
  have hh : max 0 (1 - log m / logScale ε) = 1 - lengthProfile ε m / logScale ε := by
    unfold lengthProfile
    rcases le_total (logScale ε) (log m) with h' | h'
    · rw [min_eq_left h', div_self hl.ne', sub_self, max_eq_left]
      exact sub_nonpos.mpr ((one_le_div hl).mpr h')
    · rw [min_eq_right h', max_eq_right (sub_nonneg.mpr ((div_le_one hl).mpr h'))]
  have hb : |E (erasure ε) / ε - logScale ε -
      (erasureDeficit ε m / ε - lengthProfile ε m)| ≤ 98 * √(logScale ε) := by
    rw [abs_le]
    obtain ⟨hl, hu⟩ := abs_le.mp (E_normalized h)
    obtain ⟨ha, hb⟩ := abs_le.mp (uniform_bound h hm)
    constructor <;> linarith
  have e : normalizedGap ε m - (1 - lengthProfile ε m / logScale ε) =
      (E (erasure ε) / ε - logScale ε -
        (erasureDeficit ε m / ε - lengthProfile ε m)) / logScale ε := by
    rw [normalizedGap, ← div_div, sub_div, sub_div, sub_div, sub_div, div_self hl.ne']
    ring
  rw [hh, e, abs_div, abs_of_pos hl, div_le_div_iff₀ hl hs]
  have ht := mul_le_mul_of_nonneg_right hb hs.le
  rw [mul_assoc (98 : ℝ), ← sq, Real.sq_sqrt hl.le] at ht
  exact ht

end Length

end B0184
