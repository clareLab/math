module

public import B0198.Arithmetic.HarmonicSummation
public import B0198.Arithmetic.SquarefreeHarmonic
public import B0198.Arithmetic.ModulusCancellation

public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem harmonicSum_le_of_partialSum (f : IntegralIdeal K → ℂ) {T B C δ : ℝ}
    (ht : 1 ≤ T) (hc : 0 < C) (hd : 0 < δ)
    (hi : ∀ n : ℕ, (n : ℝ) ≤ T → ‖harmonicSum f n‖ ≤ B)
    (hu : ∀ n : ℕ, ‖partialSum f n‖ ≤ C * n)
    (hl : ∀ n : ℕ, T < (n : ℝ) → ‖partialSum f n‖ ≤ C * (n : ℝ) ^ (1 - δ))
    (X : ℝ) :
    ‖harmonicSum f X‖ ≤ B + C + C * (∑' i : ℕ, (i : ℝ) ^ (-δ - 1)) + C := by
  let g (i : ℕ) := (i : ℝ) ^ (-δ - 1)
  have hg (i : ℕ) : 0 ≤ g i := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs : Summable g := Real.summable_nat_rpow.mpr (by linarith)
  have hp (n : ℕ) : ‖partialSum f n / ((n : ℂ) + 1)‖ ≤ C := by
    rw [norm_div, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    exact (hu n).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hc.le)
  have he (n : ℕ) :
      ‖harmonicRemainder f n‖ ≤ B + C + C * ∑ i ∈ range (n+1), g i := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases le_or_gt (n : ℝ) T with hn | hn
      · exact (norm_sub_le _ _).trans ((add_le_add (hi n hn) (hp n)).trans
          (le_add_of_nonneg_right (mul_nonneg hc.le (sum_nonneg fun i _ => hg i))))
      cases n with
      | zero => simp at hn; linarith
      | succ n =>
        have ha : (0 : ℝ) < ↑(n+1 : ℕ) := by positivity
        have h :
            ‖partialSum f (n+1) / ((n : ℂ) + 1) / ((n : ℂ) + 1 + 1)‖ ≤ C * g (n+1) := by
          rw [← Nat.cast_succ (R := ℂ), norm_div, norm_div, ← Complex.ofReal_natCast,
            ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos (by positivity)]
          refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hl _ hn) ha.le)
            (by positivity)).trans ?_
          refine (div_le_div_of_nonneg_left (by positivity) ha
            (le_add_of_nonneg_right zero_le_one)).trans_eq ?_
          unfold g
          rw [mul_div_assoc, mul_div_assoc, ← Real.rpow_sub_one ha.ne',
            ← Real.rpow_sub_one ha.ne', show (1 - δ - 1 - 1) = -δ - 1 by ring]
        rw [harmonicRemainder_step, sum_range_succ _ (n+1), mul_add, ← add_assoc]
        exact (norm_add_le _ _).trans (add_le_add (ih n (Nat.lt_succ_self _)) h)
  rw [← harmonicSum_floor f X]
  let n := ⌊X⌋₊
  have hh := (he n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun i _ => hg i)) hc.le))
  have h := (norm_add_le _ _).trans (add_le_add hh (hp n))
  rwa [harmonicRemainder, sub_add_cancel] at h

end B0198.Arithmetic
