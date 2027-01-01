module

public import B0198.Arithmetic.NegativeProjection

public section

namespace B0198.Arithmetic

open Filter
open scoped Topology

theorem affine_log_le_quarter (A B : ℝ) :
    ∀ᶠ b : ℝ in atTop, A + B * Real.log b ≤ b / 4 := by
  have ht : Tendsto (fun b : ℝ => Real.log b / b) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have he := (tendsto_inv_atTop_zero.const_mul A).add (ht.const_mul B)
  rw [mul_zero, mul_zero, add_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    eventually_gt_atTop 0] with b hb hp
  have h : (A + B * Real.log b) / b ≤ 1 / 4 := by
    rw [add_div, mul_div_assoc, div_eq_mul_inv A]
    exact hb.le
  exact ((div_le_iff₀ hp).mp h).trans_eq (by ring)

theorem modulus_log_bound {K : Type*} [Field K] [NumberField K]
    (m : IntegralIdeal K) {D b : ℝ} (hd : 0 < D) (hb : 1 ≤ b)
    (hm : Real.log (idealNorm m) ≤ D * b ^ 9) :
    Real.log (1 + Real.log (2 * idealNorm m)) ≤
      Real.log (2 + D) + 9 * Real.log b := by
  have hp := one_pos.trans_le hb
  have hn := idealNorm_pos m
  have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have he : 1 + Real.log (2 * idealNorm m) ≤ (2 + D) * b ^ 9 := by
    rw [Real.log_mul (by norm_num) hn.ne', add_mul]
    linarith [one_le_pow₀ (n := 9) hb]
  have hl := Real.log_nonneg (show 1 ≤ 2 * idealNorm m by linarith [one_le_idealNorm m])
  refine (Real.log_le_log (by linarith : 0 < 1 + Real.log (2 * idealNorm m)) he).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]

theorem mertens_exp_pow (K : Type*) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ b : ℝ in atTop,
      reciprocalSum (fun _ : PrimeIdeal K => True) (Real.exp (b ^ n)) ≤
        B + n * Real.log b := by
  obtain ⟨B, hb, h⟩ := mertens K
  refine ⟨B, hb, ?_⟩
  have ht := Real.tendsto_exp_atTop.comp (tendsto_pow_atTop hn.ne')
  filter_upwards [ht.eventually (eventually_ge_atTop 3)] with b he
  have hh := (abs_le.mp (h _ he)).2
  simp only [Function.comp_apply, Real.log_exp, Real.log_pow] at hh
  linarith

end B0198.Arithmetic
