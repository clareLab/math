module

public import B0208.Controlled.Positivity
public import B0208.Corollary

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077
open scoped ComplexOrder

section Monotone

theorem mul_logb_two_add_div_le_of_le {x y n : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * Real.logb 2 (2 + n / x) ≤ y * Real.logb 2 (2 + n / y) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb1 : 1 ≤ 2 + n / y := by
    have := div_nonneg hn hy
    linarith
  rcases hx.eq_or_lt with h0 | hx0
  · rw [← h0, zero_mul]
    exact mul_nonneg hy (Real.logb_nonneg one_lt_two hb1)
  · have hy0 : 0 < y := hx0.trans_le hxy
    have hb : 0 < 2 + n / y := by linarith
    have ha : 0 < 2 + n / x := by
      have := div_nonneg hn hx0.le
      linarith
    have h1 : Real.log (2 + n / x) - Real.log (2 + n / y) ≤
        (n / x - n / y) / (2 + n / y) := by
      rw [← Real.log_div ha.ne' hb.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
      have e : (2 + n / x) / (2 + n / y) - 1 = (n / x - n / y) / (2 + n / y) := by
        rw [div_sub_one hb.ne']
        congr 1
        ring
      linarith
    have h2 : (n / y) / (2 + n / y) ≤ Real.log (2 + n / y) := by
      have h := Real.one_sub_inv_le_log_of_pos hb
      have e : (n / y) / (2 + n / y) ≤ 1 - (2 + n / y)⁻¹ := by
        rw [div_le_iff₀ hb, sub_mul, one_mul, inv_mul_cancel₀ hb.ne']
        linarith
      linarith
    have hx' := hx0.ne'
    have hy' := hy0.ne'
    have h3 : x * (n / x - n / y) = (y - x) * (n / y) := by
      field_simp
    have h3' : x * ((n / x - n / y) / (2 + n / y)) = (y - x) * ((n / y) / (2 + n / y)) := by
      rw [← mul_div_assoc, h3, mul_div_assoc]
    have e1 := mul_le_mul_of_nonneg_left h1 hx0.le
    have e2 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ y - x)
    have key : x * Real.log (2 + n / x) ≤ y * Real.log (2 + n / y) := by nlinarith
    rw [Real.logb, Real.logb, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right key hl.le

end Monotone

section Bounds

variable {r k : ℕ}

theorem sq_tolerance (k : ℕ) : (Real.sqrt (1 / 2 ^ k) / 3) ^ 2 = 1 / (9 * 2 ^ k) := by
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem natCast_size_le (hr : 2 ≤ r) (hk : 2 ^ k ≤ r) :
    (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) ≤ 2 * (r : ℝ) ^ 12 := by
  have hkr : (k : ℝ) ≤ r := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast (h1.trans_le hk).le
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have h10 : (r : ℝ) ^ 10 ≤ (r : ℝ) ^ 11 := pow_le_pow_right₀ hr1 (by norm_num)
  have h11 : (r : ℝ) ≤ (r : ℝ) ^ 11 := by
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ 11 := pow_le_pow_right₀ hr1 (by norm_num)
  have h12 : 2 * (r : ℝ) ^ 11 ≤ (r : ℝ) ^ 12 := by
    have e : (r : ℝ) ^ 12 = (r : ℝ) * (r : ℝ) ^ 11 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hr2 (by positivity)
  push_cast
  nlinarith

theorem pow_twelve_le_natCast_size (k r : ℕ) :
    (r : ℝ) ^ 12 ≤ (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) := by
  push_cast
  nlinarith [pow_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) 10, Nat.cast_nonneg (α := ℝ) k]

theorem logb_le_of_two_pow_le (hk : 2 ^ k ≤ r) : (k : ℝ) ≤ Real.logb 2 r := by
  have h : ((2 : ℝ) ^ k) ≤ r := by exact_mod_cast hk
  calc (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    _ ≤ Real.logb 2 r := Real.logb_le_logb_of_le one_lt_two (by positivity) h

theorem mul_logb_div_sq_tolerance_le (hr : 2 ≤ r) (hk : 2 ^ k ≤ r) {e : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ 25 * r / 2 ^ k) :
    e * Real.logb 2 (2 + ((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) / e) /
        (Real.sqrt (1 / 2 ^ k) / 3) ^ 2 ≤ 225 * r * (12 * Real.logb 2 r + 1) := by
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hk' : (2 : ℝ) ^ k ≤ r := by exact_mod_cast hk
  have hy : 0 < 25 * (r : ℝ) / 2 ^ k := by positivity
  have hmono := mul_logb_two_add_div_le_of_le
    (n := (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ))) (Nat.cast_nonneg _) he0 he
  have hnr := natCast_size_le hr hk
  have hr12 : (4096 : ℝ) ≤ (r : ℝ) ^ 12 := by
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    calc (4096 : ℝ) = 2 ^ 12 := by norm_num
      _ ≤ (r : ℝ) ^ 12 := pow_le_pow_left₀ (by norm_num) h2 12
  have harg : 2 + (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) / (25 * r / 2 ^ k) ≤
      2 * (r : ℝ) ^ 12 := by
    have h1 : (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) / (25 * r / 2 ^ k) ≤
        (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) / 25 := by
      rw [div_le_div_iff₀ hy (by norm_num)]
      have : 25 * (r : ℝ) / 2 ^ k ≥ 25 := by
        rw [ge_iff_le, le_div_iff₀ hpk]
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (k + r ^ 10 * (r ^ 2 + 1))]
    linarith
  have hlog : Real.logb 2 (2 + (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) / (25 * r / 2 ^ k)) ≤
      1 + 12 * Real.logb 2 r := by
    calc _ ≤ Real.logb 2 (2 * (r : ℝ) ^ 12) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) harg
      _ = 1 + 12 * Real.logb 2 r := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two,
            Real.logb_pow]
          push_cast
          ring
  have hlog0 : 0 ≤ Real.logb 2 (2 + (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) / (25 * r / 2 ^ k)) :=
    Real.logb_nonneg one_lt_two (by
      have := div_nonneg (Nat.cast_nonneg (α := ℝ) (k + r ^ 10 * (r ^ 2 + 1))) hy.le
      linarith)
  rw [sq_tolerance, div_div_eq_mul_div, div_one]
  calc e * Real.logb 2 (2 + (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) / e) * (9 * 2 ^ k) ≤
        25 * r / 2 ^ k * Real.logb 2 (2 + (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) /
          (25 * r / 2 ^ k)) * (9 * 2 ^ k) :=
        mul_le_mul_of_nonneg_right hmono (by positivity)
    _ ≤ 25 * r / 2 ^ k * (1 + 12 * Real.logb 2 r) * (9 * 2 ^ k) := by
        gcongr
    _ = 225 * r * (12 * Real.logb 2 r + 1) := by
        field_simp
        ring

theorem le_mul_logb_div_sq_tolerance (hr : 2 ≤ r) (hk : 2 ^ k ≤ r) {c e : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hce : c * r / 2 ^ k ≤ e) :
    99 * c * r * Real.logb 2 r ≤
      e * Real.logb 2 (2 + ((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) / e) /
        (Real.sqrt (1 / 2 ^ k) / 3) ^ 2 := by
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hk' : (2 : ℝ) ^ k ≤ r := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hy : 0 < c * (r : ℝ) / 2 ^ k := by positivity
  have hmono := mul_logb_two_add_div_le_of_le
    (n := (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ))) (Nat.cast_nonneg _) hy.le hce
  have hn12 := pow_twelve_le_natCast_size k r
  have harg : (r : ℝ) ^ 11 ≤
      2 + (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) / (c * r / 2 ^ k) := by
    have h1 : (r : ℝ) ^ 11 ≤ (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) / (c * r / 2 ^ k) := by
      rw [le_div_iff₀ hy]
      have e : (r : ℝ) ^ 11 * (c * r / 2 ^ k) = c / 2 ^ k * (r : ℝ) ^ 12 := by
        field_simp
      rw [e]
      have hc2 : c / 2 ^ k ≤ 1 := by
        rw [div_le_one hpk]
        linarith
      have h12 : 0 ≤ (r : ℝ) ^ 12 := by positivity
      have := mul_le_mul_of_nonneg_right hc2 h12
      linarith
    linarith
  have hlog : 11 * Real.logb 2 r ≤
      Real.logb 2 (2 + (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) / (c * r / 2 ^ k)) := by
    calc 11 * Real.logb 2 r = Real.logb 2 ((r : ℝ) ^ 11) := by
          rw [Real.logb_pow]
          push_cast
          ring
      _ ≤ _ := Real.logb_le_logb_of_le one_lt_two (by positivity) harg
  rw [sq_tolerance, div_div_eq_mul_div, div_one]
  calc 99 * c * r * Real.logb 2 r = c * r / 2 ^ k * (11 * Real.logb 2 r) * (9 * 2 ^ k) := by
        field_simp
        ring
    _ ≤ c * r / 2 ^ k * Real.logb 2 (2 + (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) /
          (c * r / 2 ^ k)) * (9 * 2 ^ k) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hmono (by positivity)

theorem logb_one_div_tolerance_eq (k : ℕ) :
    Real.logb 2 (1 / (Real.sqrt (1 / 2 ^ k) / 3)) = Real.logb 2 3 + k / 2 := by
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hs : Real.sqrt (1 / 2 ^ k) = (Real.sqrt (2 ^ k))⁻¹ := by
    rw [one_div, Real.sqrt_inv]
  have hsq : 0 < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.mpr hpk
  rw [hs, one_div_div, div_inv_eq_mul, Real.logb_mul (by norm_num) hsq.ne']
  congr 1
  rw [Real.logb, Real.log_sqrt hpk.le, Real.log_pow]
  field_simp [(Real.log_pos one_lt_two).ne']

theorem logb_coefficient_bound_ge (hr : 1 ≤ r) :
    (r : ℝ) * Real.logb 2 r / 2 - 767 / 1000 * r - 5 * Real.logb 2 r - 1 ≤
      Real.logb 2 ((2 / 3 - 9 / 2048) * Real.sqrt r.factorial /
        ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4))) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hq : (0 : ℝ) < (9 / 8 : ℝ) ^ ((r : ℝ) / 4) := by positivity
  have hlog2 := Real.log_two_gt_d9
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstir : (r : ℝ) * Real.log r - Real.log r.factorial ≤ r := by
    have h := Real.pow_div_factorial_le_exp (r : ℝ) hr0.le r
    have h' := Real.log_le_log (div_pos (pow_pos hr0 r) hfac) h
    rw [Real.log_exp, Real.log_div (pow_pos hr0 r).ne' hfac.ne', Real.log_pow] at h'
    exact h'
  have hc : (0 : ℝ) < 2 / 3 - 9 / 2048 := by norm_num
  have hsf : 0 < Real.sqrt r.factorial := Real.sqrt_pos.mpr hfac
  have h98 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
    linarith
  have hc0 : -Real.log 2 ≤ Real.log (2 / 3 - 9 / 2048 : ℝ) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log ((2 / 3 - 9 / 2048) * Real.sqrt r.factorial /
      ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4))) = Real.log (2 / 3 - 9 / 2048) +
        Real.log r.factorial / 2 - (5 * Real.log r + r / 4 * Real.log (9 / 8)) := by
    rw [Real.log_div (mul_pos hc hsf).ne' (mul_pos (pow_pos hr0 5) hq).ne',
      Real.log_mul hc.ne' hsf.ne', Real.log_mul (pow_pos hr0 5).ne' hq.ne', Real.log_sqrt hfac.le,
      Real.log_pow, Real.log_rpow (by norm_num)]
    push_cast
    ring
  have hp3 : (r : ℝ) / 4 * Real.log (9 / 8) ≤ r / 32 := by nlinarith
  rw [Real.logb, Real.logb, hb, le_div_iff₀ hl]
  have hkey : (r : ℝ) * (Real.log r / Real.log 2) / 2 * Real.log 2 = r * Real.log r / 2 := by
    field_simp
  have hkey2 : 5 * (Real.log r / Real.log 2) * Real.log 2 = 5 * Real.log r := by
    field_simp
  have hrl : (6931471803 / 10000000000 : ℝ) * r ≤ r * Real.log 2 := by nlinarith
  linarith [hkey, hkey2, hrl, hstir, hc0, hp3]

end Bounds

section Large

variable {r k : ℕ}

theorem averageLeastChoiEntropy_controlled_gt (hr : 2 ^ 29 ≤ r) (hk : 2 ^ k ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1)) :
    (2 : ℝ) ^ (-40 : ℤ) * r / 2 ^ k <
      B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) := by
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  have hV := controlledUnitary_mem_unitaryGroup k (determinantUnitary_mem_unitaryGroup hn)
  have he0 := B0150.averageLeastChoiEntropy_nonneg two_pos hV
  have hδ : (2 : ℝ) ^ (-40 : ℤ) = 1 / 1099511627776 := by norm_num
  rw [hδ]
  by_contra hle
  push Not at hle
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hs0 : 0 < Real.sqrt (1 / (2 : ℝ) ^ k) :=
    lt_of_lt_of_le (by positivity) (le_sqrt_one_div_two_pow k)
  have hε0 : 0 < Real.sqrt (1 / (2 : ℝ) ^ k) / 3 := by positivity
  have hε1 : Real.sqrt (1 / (2 : ℝ) ^ k) / 3 < 1 := by
    have := sqrt_one_div_two_pow_le_one k
    linarith
  obtain ⟨π, hπ⟩ := B0150.coefficientCost.1 2 le_rfl _ _ hV
  obtain ⟨M, c, W, -, hW, herr, hcost⟩ := hπ _ hε0 hε1
  have hsum : permutationOperator (q := 2) π * ∑ a, c a • productOperator (W a) =
      ∑ a, c a • (permutationOperator π * productOperator (W a)) := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Matrix.mul_smul _ _ _
  rw [hsum] at herr
  simp only [Nat.cast_ofNat] at herr hcost
  have hS := coefficient_sum_ge_of_controlledUnitary hr2 hn (fun _ => π) c
    (fun a i => posSemidef_one_sub_of_mem_unitaryGroup (hW a i)) herr
  have hbpos : 0 < (2 / 3 - 9 / 2048) * Real.sqrt r.factorial /
      ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) := by
    have : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  have hSpos := lt_of_lt_of_le hbpos hS
  have hlow := logb_coefficient_bound_ge (r := r) (by omega)
  have hlogS := Real.logb_le_logb_of_le one_lt_two hbpos hS
  have hlogT : Real.logb 2 (∑ a, ‖c a‖) ≤ Real.logb 2 (1 + M + ∑ a, ‖c a‖) :=
    Real.logb_le_logb_of_le one_lt_two hSpos (by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      linarith)
  have hy : 0 ≤ 1 / 1099511627776 * (r : ℝ) / 2 ^ k := by positivity
  have hmono := mul_logb_two_add_div_le_of_le
    (n := (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ))) (Nat.cast_nonneg _) he0 hle
  have hnr := natCast_size_le hr2 hk
  have hk' : (2 : ℝ) ^ k ≤ r := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hyp : 0 < 1 / 1099511627776 * (r : ℝ) / 2 ^ k := by positivity
  have harg : 2 + (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) / (1 / 1099511627776 * r / 2 ^ k) ≤
      4398046511104 * (r : ℝ) ^ 12 := by
    have h1 : (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) / (1 / 1099511627776 * r / 2 ^ k) ≤
        1099511627776 * (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) := by
      rw [div_le_iff₀ hyp]
      have : 1 / 1099511627776 * (r : ℝ) / 2 ^ k ≥ 1 / 1099511627776 := by
        rw [ge_iff_le, le_div_iff₀ hpk]
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (k + r ^ 10 * (r ^ 2 + 1))]
    have hr12 : (1 : ℝ) ≤ (r : ℝ) ^ 12 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
    linarith
  have hlogarg : Real.logb 2 (2 + (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) /
      (1 / 1099511627776 * r / 2 ^ k)) ≤ 42 + 12 * Real.logb 2 r := by
    calc _ ≤ Real.logb 2 (4398046511104 * (r : ℝ) ^ 12) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) harg
      _ = 42 + 12 * Real.logb 2 r := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
            show (4398046511104 : ℝ) = 2 ^ (42 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one one_lt_two]
          push_cast
          ring
  have hX : B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) *
      Real.logb 2 (2 + (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) /
        B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn))) /
        (Real.sqrt (1 / 2 ^ k) / 3) ^ 2 ≤ 9 / 1099511627776 * r * (42 + 12 * Real.logb 2 r) := by
    rw [sq_tolerance, div_div_eq_mul_div, div_one]
    calc _ ≤ 1 / 1099511627776 * r / 2 ^ k * Real.logb 2 (2 +
          (((k + r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) / (1 / 1099511627776 * r / 2 ^ k)) *
          (9 * 2 ^ k) := mul_le_mul_of_nonneg_right hmono (by positivity)
      _ ≤ 1 / 1099511627776 * r / 2 ^ k * (42 + 12 * Real.logb 2 r) * (9 * 2 ^ k) := by
          gcongr
      _ = 9 / 1099511627776 * r * (42 + 12 * Real.logb 2 r) := by
          field_simp
  have hε := logb_one_div_tolerance_eq k
  have h3 := logb_two_three_le
  have hkL := logb_le_of_two_pow_le hk
  have hL29 : (29 : ℝ) ≤ Real.logb 2 r := by
    have h := logb_le_of_two_pow_le hr
    exact_mod_cast h
  have hr29 : (536870912 : ℝ) ≤ r := by
    have h : (536870912 : ℕ) ≤ r := by
      have h' := hr
      norm_num at h'
      exact h'
    exact_mod_cast h
  have hp1 : 29 * (r : ℝ) ≤ r * Real.logb 2 r := by nlinarith
  have hp2 : 536870912 * Real.logb 2 r ≤ r * Real.logb 2 r := by nlinarith
  rw [Real.logb_self_eq_one one_lt_two] at hcost
  linarith

end Large

section Assembly

theorem pow_ten_identity (r : ℕ) : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1) := by ring

noncomputable def controlledWitness (r k : ℕ) :
    Matrix (Fin (k + r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (k + r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ :=
  controlledUnitary k (determinantUnitary (pow_ten_identity r))

@[irreducible] def smallPairs : Finset (ℕ × ℕ) :=
  ((range (2 ^ 29)) ×ˢ (range 30)).filter fun p => 2 ≤ p.1 ∧ 2 ^ p.2 ≤ p.1

theorem mem_smallPairs {p : ℕ × ℕ} :
    p ∈ smallPairs ↔ (p.1 < 2 ^ 29 ∧ p.2 < 30) ∧ 2 ≤ p.1 ∧ 2 ^ p.2 ≤ p.1 := by
  unfold smallPairs
  simp only [mem_filter, mem_product, mem_range]

theorem smallPairs_nonempty : smallPairs.Nonempty :=
  ⟨(2, 0), mem_smallPairs.mpr ⟨⟨by norm_num, by norm_num⟩, le_rfl, by norm_num⟩⟩

noncomputable def smallPairsMinimum : ℝ :=
  smallPairs.inf' smallPairs_nonempty fun p =>
    B0150.averageLeastChoiEntropy (controlledWitness p.1 p.2) * 2 ^ p.2 / p.1

theorem smallPairsMinimum_pos : 0 < smallPairsMinimum := by
  unfold smallPairsMinimum
  rw [Finset.lt_inf'_iff]
  intro p hp
  have hp' := (mem_smallPairs.mp hp).2
  have he := averageLeastChoiEntropy_controlled_pos (pow_ten_identity p.1) hp'.1 (k := p.2)
  have hp0 : (0 : ℝ) < p.1 := by exact_mod_cast (by omega : 0 < p.1)
  exact div_pos (mul_pos he (by positivity)) hp0

noncomputable def precisionConstant : ℝ := min ((2 : ℝ) ^ (-40 : ℤ)) smallPairsMinimum

theorem exists_expansion_cost_le {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ^ k ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1)) :
    ∃ (π : Perm (Fin (k + r ^ 10 * (r ^ 2 + 1)))) (M : ℕ) (c : Fin M → ℂ)
      (W : Fin M → Fin (k + r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ a b, ‖c a‖ = ‖c b‖) ∧ (∀ a i, W a i ∈ unitaryGroup (Fin 2) ℂ) ∧
      frobeniusNorm (controlledUnitary k (determinantUnitary hn) -
          permutationOperator π * ∑ a, c a • productOperator (W a)) /
          Real.sqrt (2 ^ (k + r ^ 10 * (r ^ 2 + 1))) ≤ Real.sqrt (1 / 2 ^ k) / 3 ∧
      Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ 810000000000 * r * Real.logb 2 r := by
  have hV := controlledUnitary_mem_unitaryGroup k (determinantUnitary_mem_unitaryGroup hn)
  have he0 := B0150.averageLeastChoiEntropy_nonneg two_pos hV
  have he25 := averageLeastChoiEntropy_controlled_le hr hk hn
  have hs0 : 0 < Real.sqrt (1 / (2 : ℝ) ^ k) :=
    lt_of_lt_of_le (by positivity) (le_sqrt_one_div_two_pow k)
  have hε0 : 0 < Real.sqrt (1 / (2 : ℝ) ^ k) / 3 := by positivity
  have hε1 : Real.sqrt (1 / (2 : ℝ) ^ k) / 3 < 1 := by
    have := sqrt_one_div_two_pow_le_one k
    linarith
  obtain ⟨π, hπ⟩ := B0150.coefficientCost.1 2 le_rfl _ _ hV
  obtain ⟨M, c, W, hc, hW, herr, hcost⟩ := hπ _ hε0 hε1
  simp only [Nat.cast_ofNat] at herr hcost
  refine ⟨π, M, c, W, hc, hW, herr, ?_⟩
  rw [Real.logb_self_eq_one one_lt_two] at hcost
  have hX := mul_logb_div_sq_tolerance_le hr hk he0 he25
  have hε := logb_one_div_tolerance_le k
  have hkL := logb_le_of_two_pow_le hk
  have hL1 : (1 : ℝ) ≤ Real.logb 2 r := by
    have h := logb_le_of_two_pow_le (k := 1) (by simpa using hr)
    simpa using h
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp1 : (r : ℝ) ≤ r * Real.logb 2 r := by nlinarith
  have hp2 : 2 * Real.logb 2 r ≤ r * Real.logb 2 r := by nlinarith
  linarith

theorem controlledPrecisionCost : Statements.ControlledPrecisionCost := by
  refine ⟨precisionConstant, lt_min (by positivity) smallPairsMinimum_pos,
    (min_le_left _ _).trans (by norm_num), fun r k hr hk => ?_⟩
  have hn := pow_ten_identity r
  have hV := controlledUnitary_mem_unitaryGroup k (determinantUnitary_mem_unitaryGroup hn)
  have hepos := averageLeastChoiEntropy_controlled_pos hn hr (k := k)
  have he25 := averageLeastChoiEntropy_controlled_le hr hk hn
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hlarge : 2 ^ 29 ≤ r → (2 : ℝ) ^ (-40 : ℤ) * r / 2 ^ k <
      B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) :=
    fun h => averageLeastChoiEntropy_controlled_gt h hk hn
  have hc0 : 0 < precisionConstant := lt_min (by positivity) smallPairsMinimum_pos
  have hc1 : precisionConstant ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hce : precisionConstant * r / 2 ^ k ≤
      B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) := by
    by_cases h29 : 2 ^ 29 ≤ r
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Nat.cast_nonneg r)) hpk.le).trans (hlarge h29).le
    · have hk29 : k < 30 := by
        have h1 : 2 ^ k < 2 ^ 29 := lt_of_le_of_lt hk (lt_of_not_ge h29)
        have h2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
        omega
      have hmem : (r, k) ∈ smallPairs :=
        mem_smallPairs.mpr ⟨⟨lt_of_not_ge h29, hk29⟩, hr, hk⟩
      have hmin : smallPairsMinimum ≤
          B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) * 2 ^ k / r :=
        by unfold smallPairsMinimum; exact Finset.inf'_le _ hmem
      have hcm : precisionConstant ≤
          B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) * 2 ^ k / r :=
        (min_le_right _ _).trans hmin
      rw [div_le_iff₀ hpk]
      rw [le_div_iff₀ hr0] at hcm
      linarith
  refine ⟨controlledUnitary k (determinantUnitary hn), hV,
    fun A => vonNeumannEntropy_choiVector_controlled_le hr hk hn A, hce, he25, hlarge,
    fun m π c G hG hΦ => ⟨coefficient_sum_ge_of_controlledUnitary hr hn π c hG hΦ,
      logb_cost_ge_of_controlledUnitary hr hn π c hG hΦ⟩,
    exists_expansion_cost_le hr hk hn,
    le_mul_logb_div_sq_tolerance hr hk hc0 hc1 hce,
    mul_logb_div_sq_tolerance_le hr hk hepos.le he25⟩

end Assembly

end B0208
