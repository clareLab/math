module

public import B0198.Arithmetic.NegativeReciprocals

public section

namespace B0198.Arithmetic

open scoped ContDiff

universe u

theorem smoothRaySum_of_rapidDecay (h : Statements.RapidDecayRaySum.{u}) :
    Statements.SmoothRaySum.{u} := by
  intro n W hW hc hs
  choose C hp ht using fun d => h d W hW hc hs
  let D := (∑ i ∈ Finset.range (n+1), C i) + 1
  have hd : 0 < D := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => (hp i).le) one_pos
  refine ⟨D, hd, fun K _ _ hn χ hχ Y hy => ?_⟩
  let d := Module.finrank ℚ K
  let M := 2 * absoluteDiscriminant K * idealNorm χ.modulus
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_absoluteDiscriminant K))
    (one_le_idealNorm _)
  have he : C d ≤ D := (Finset.single_le_sum (f := C) (fun i _ => (hp i).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_add_of_nonneg_right zero_le_one)
  have hl : M ^ (4 * d + 2) ≤ rayBound n χ :=
    pow_le_pow_right₀ hm (by unfold d; omega)
  have hY : Y ^ (-1 - 2 / (d : ℝ)) ≤ Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hy
    linarith [show (0 : ℝ) ≤ 2 / d by positivity]
  have hM := one_pos.trans_le hm
  have hY' := one_pos.trans_le hy
  exact (ht d K rfl χ hχ Y hy).trans
    (mul_le_mul (mul_le_mul he hl (pow_pos hM _).le hd.le) hY
      (Real.rpow_nonneg hY'.le _) (mul_nonneg hd.le ((pow_pos hM _).le.trans hl)))

end B0198.Arithmetic
