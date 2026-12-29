module

public import B0184.Length.Rate

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Length

variable {ε : ℝ} {m : ℕ}

theorem scale_sqrt (h : ScaleAtLeastSixtyFour ε) :
    8 ≤ √(logScale ε) ∧ log (logScale ε) ≤ 2 * √(logScale ε) := by
  have hl := h.2.2
  have hl' : 0 ≤ logScale ε := by linarith
  have hu := Real.log_le_log (show 0 < logScale ε by linarith)
    (show logScale ε ≤ 1 + logScale ε by linarith)
  exact ⟨by nlinarith [Real.sq_sqrt hl', Real.sqrt_nonneg (logScale ε)],
    hu.trans (log_one_add_le_two_sqrt hl')⟩

theorem short_iff (h : ScaleAtLeastSixtyFour ε) (hm : 0 < m) :
    (m : ℝ) * ε ≤ 1 / logScale ε ^ 2 ↔
      log (m : ℝ) ≤ logScale ε - 2 * log (logScale ε) := by
  have he := h.1
  have hl : 0 < logScale ε := by linarith [h.2.2]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) he.ne', one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat]
  have e : log ε = -logScale ε := by simp [logScale]
  rw [e]
  constructor <;> intro h' <;> linarith

theorem exists_length (h : ScaleAtLeastSixtyFour ε) :
    ∃ k : ℕ, 0 < k ∧ logScale ε - 8 * √(logScale ε) ≤ log k ∧
      log k ≤ logScale ε - 3 * log (logScale ε) := by
  let L := logScale ε
  have hl : 64 ≤ L := h.2.2
  obtain ⟨hs, hs'⟩ := scale_sqrt h
  have he : 0 ≤ L - 8 * √L := by
    have hh : 8 ≤ √L := hs
    nlinarith [Real.sq_sqrt (show 0 ≤ L by linarith)]
  let x := exp (L - 8 * √L)
  have hx : 1 ≤ x := Real.one_le_exp_iff.mpr he
  have hx' : 0 < x := by linarith
  let k := ⌈x⌉₊
  have hk : x ≤ k := Nat.le_ceil _
  have hk' : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one hx'.le
  have hp := hx'.trans_le hk
  refine ⟨k, Nat.cast_pos.mp hp, (Real.le_log_iff_exp_le hp).mpr hk, ?_⟩
  have hh := Real.log_le_log hp (show (k : ℝ) ≤ 2 * x by linarith)
  rw [Real.log_mul (by norm_num) hx'.ne', show log x = L - 8 * √L from Real.log_exp _] at hh
  unfold L at hh
  linarith [Real.log_two_lt_d9]

theorem short_sqrt (h : ScaleAtLeastSixtyFour ε) (hm : 0 < m)
    (hs : (m : ℝ) * ε ≤ 1 / logScale ε ^ 2) :
    log m - 40 * √(logScale ε) ≤ erasureDeficit ε m / ε := by
  have hl : 0 < logScale ε := by linarith [h.2.2]
  have hu := Real.log_nonneg (show 1 ≤ logScale ε by linarith [h.2.2])
  have ht := (short_iff h hm).mp hs
  have hh : √(log (2 * (m : ℝ))) ≤ √(logScale ε) + 1 := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hl.le, Real.sqrt_nonneg (logScale ε),
      Real.log_two_lt_d9]⟩
  linarith [short_lower h hm hs, (scale_sqrt h).1]

end Length

end B0184
