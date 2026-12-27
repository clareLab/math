module

public import B0142.Detection.Root
public import B0142.OneDim.Normal
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace B0142

open Real Set Finset MeasureTheory ProbabilityTheory
open scoped Interval

theorem abs_exp_sub_sum_fourteen_le {x : ℝ} (hx : |x| ≤ 1) :
    |exp x - ∑ m ∈ range 14, x ^ m / m.factorial| ≤ |x| ^ 14 * (15 / 1220496076800) := by
  refine (Real.exp_bound hx (n := 14) (by norm_num)).trans (le_of_eq ?_)
  norm_num [Nat.factorial]

theorem le_exp_of_taylor {x b : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : b ≤ ∑ m ∈ range 14, x ^ m / m.factorial - x ^ 14 * (15 / 1220496076800)) :
    b ≤ exp x := by
  have := (abs_sub_le_iff.1 (abs_exp_sub_sum_fourteen_le (abs_le.2 ⟨by linarith, h1⟩))).2
  rw [abs_of_nonneg h0] at this
  linarith

theorem exp_le_of_taylor {x b : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : ∑ m ∈ range 14, x ^ m / m.factorial + x ^ 14 * (15 / 1220496076800) ≤ b) :
    exp x ≤ b := by
  have := (abs_sub_le_iff.1 (abs_exp_sub_sum_fourteen_le (abs_le.2 ⟨by linarith, h1⟩))).1
  rw [abs_of_nonneg h0] at this
  linarith

theorem exp_eq_sq_half (x : ℝ) : exp x = exp (x / 2) ^ 2 := by
  rw [sq, ← exp_add]
  ring_nf

theorem cosh_sinh_bounds {z l u : ℝ} (hl : 0 < l) (h1 : l ≤ exp z) (h2 : exp z ≤ u) :
    (l + u⁻¹) / 2 ≤ cosh z ∧ cosh z ≤ (u + l⁻¹) / 2 ∧
      (l - l⁻¹) / 2 ≤ sinh z ∧ sinh z ≤ (u - u⁻¹) / 2 := by
  have i1 : u⁻¹ ≤ exp (-z) := by
    rw [exp_neg]
    exact inv_anti₀ (exp_pos z) h2
  have i2 : exp (-z) ≤ l⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ hl h1
  rw [cosh_eq, sinh_eq]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cosh_sinh_bounds_of_taylor {z l u : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 2) (hl : 0 < l)
    (hlo : l ≤ ∑ m ∈ range 14, (z / 2) ^ m / m.factorial - (z / 2) ^ 14 * (15 / 1220496076800))
    (hhi : ∑ m ∈ range 14, (z / 2) ^ m / m.factorial + (z / 2) ^ 14 * (15 / 1220496076800) ≤ u) :
    (l ^ 2 + (u ^ 2)⁻¹) / 2 ≤ cosh z ∧ cosh z ≤ (u ^ 2 + (l ^ 2)⁻¹) / 2 ∧
      (l ^ 2 - (l ^ 2)⁻¹) / 2 ≤ sinh z ∧ sinh z ≤ (u ^ 2 - (u ^ 2)⁻¹) / 2 := by
  have e1 := le_exp_of_taylor (by linarith) (by linarith) hlo
  have e2 := exp_le_of_taylor (by linarith) (by linarith) hhi
  refine cosh_sinh_bounds (pow_pos hl 2) ?_ ?_
  · rw [exp_eq_sq_half]
    exact pow_le_pow_left₀ hl.le e1 2
  · rw [exp_eq_sq_half]
    exact pow_le_pow_left₀ (exp_pos _).le e2 2

theorem cosh_sinh_lower_root :
    (2.2449952216002 : ℝ) ≤ cosh 1.448088 ∧ cosh (1.448088 : ℝ) ≤ 2.2449952216011 ∧
      sinh (1.448088 : ℝ) ≤ 2.0099760060786 := by
  obtain ⟨c1, c2, -, s2⟩ := cosh_sinh_bounds_of_taylor (z := 1.448088) (l := 2.0627581602500)
    (u := 2.0627581602504) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact ⟨le_trans (by norm_num) c1, c2.trans (by norm_num), s2.trans (by norm_num)⟩

theorem cosh_sinh_upper_root :
    (2.2449972315774 : ℝ) ≤ cosh 1.448089 ∧ cosh (1.448089 : ℝ) ≤ 2.2449972315784 ∧
      (2.0099782510740 : ℝ) ≤ sinh 1.448089 := by
  obtain ⟨c1, c2, s1, -⟩ := cosh_sinh_bounds_of_taylor (z := 1.448089) (l := 2.0627591916294)
    (u := 2.0627591916298) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact ⟨le_trans (by norm_num) c1, c2.trans (by norm_num), le_trans (by norm_num) s1⟩

theorem logCosh_sub_lower_neg :
    2 * log (cosh 1.448088) - 1.448088 * cosh 1.448088 / sinh 1.448088 < 0 := by
  obtain ⟨hc1, hc2, hs2⟩ := cosh_sinh_lower_root
  have hs : 0 < sinh (1.448088 : ℝ) := sinh_pos_iff.2 (by norm_num)
  have hw : (1.6174076857 : ℝ) ≤ 1.448088 * cosh 1.448088 / sinh 1.448088 := by
    rw [le_div_iff₀ hs]
    linarith
  have he : (2.2449962321191 : ℝ) ≤ exp (1.6174076857 / 2) :=
    le_exp_of_taylor (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hl : 2 * log (cosh 1.448088) < 1.6174076857 := by
    rw [show 2 * log (cosh 1.448088) = log (cosh 1.448088 ^ 2) by rw [log_pow]; norm_num,
      log_lt_iff_lt_exp (pow_pos (cosh_pos _) 2), exp_eq_sq_half]
    have h1 := pow_le_pow_left₀ (cosh_pos _).le hc2 2
    have h2 := pow_le_pow_left₀ (by norm_num) he 2
    have h3 : (2.2449952216011 : ℝ) ^ 2 < 2.2449962321191 ^ 2 := by norm_num
    linarith
  linarith

theorem logCosh_sub_upper_pos :
    0 < 2 * log (cosh 1.448089) - 1.448089 * cosh 1.448089 / sinh 1.448089 := by
  obtain ⟨hc1, hc2, hs1⟩ := cosh_sinh_upper_root
  have hs : 0 < sinh (1.448089 : ℝ) := sinh_pos_iff.2 (by norm_num)
  have hw : 1.448089 * cosh 1.448089 / sinh 1.448089 ≤ (1.6174084443 : ℝ) := by
    rw [div_le_iff₀ hs]
    linarith
  have he : exp (1.6174084443 / 2) ≤ (2.2449970836477 : ℝ) :=
    exp_le_of_taylor (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hl : 1.6174084443 < 2 * log (cosh 1.448089) := by
    rw [show 2 * log (cosh 1.448089) = log (cosh 1.448089 ^ 2) by rw [log_pow]; norm_num,
      lt_log_iff_exp_lt (pow_pos (cosh_pos _) 2), exp_eq_sq_half]
    have h1 := pow_le_pow_left₀ (by norm_num) hc1 2
    have h2 := pow_le_pow_left₀ (exp_pos _).le he 2
    have h3 : (2.2449970836477 : ℝ) ^ 2 < 2.2449972315774 ^ 2 := by norm_num
    linarith
  linarith

theorem logCosh_root_mem {z : ℝ} (hz : 0 < z) (h : 2 * log (cosh z) = z / tanh z) :
    1.448088 < z ∧ z < 1.448089 := by
  rw [div_tanh_eq] at h
  refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hle ↦ ?_⟩
  · have := strictMonoOn_logCosh_sub.monotoneOn (mem_Ioi.2 hz) (mem_Ioi.2 (by norm_num)) hle
    linarith [logCosh_sub_lower_neg]
  · have := strictMonoOn_logCosh_sub.monotoneOn (mem_Ioi.2 (by norm_num)) (mem_Ioi.2 hz) hle
    linarith [logCosh_sub_upper_pos]

theorem sqrt_logCosh_root_bounds {z : ℝ} (hz : 0 < z) (h : 2 * log (cosh z) = z / tanh z) :
    (1.271773 : ℝ) < √(2 * log (cosh z)) ∧ √(2 * log (cosh z)) < 1.271774 := by
  obtain ⟨h1, h2⟩ := logCosh_root_mem hz h
  have hc1 : cosh (1.448088 : ℝ) < cosh z := cosh_lt_cosh.2 (by
    rw [abs_of_pos (by norm_num), abs_of_pos hz]
    exact h1)
  have hc2 : cosh z < cosh (1.448089 : ℝ) := cosh_lt_cosh.2 (by
    rw [abs_of_pos hz, abs_of_pos (by norm_num : (0 : ℝ) < 1.448089)]
    exact h2)
  obtain ⟨l1, -, -⟩ := cosh_sinh_lower_root
  obtain ⟨-, u2, -⟩ := cosh_sinh_upper_root
  have e1 : exp ((1.271773 : ℝ) ^ 2 / 2) ≤ 2.2449949724860 :=
    exp_le_of_taylor (by positivity) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e2 : (2.2449978276115 : ℝ) ≤ exp ((1.271774 : ℝ) ^ 2 / 2) :=
    le_exp_of_taylor (by positivity) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  constructor
  · rw [lt_sqrt (by norm_num)]
    have : (1.271773 : ℝ) ^ 2 / 2 < log (cosh z) := by
      rw [lt_log_iff_exp_lt (cosh_pos z)]
      linarith
    linarith
  · rw [sqrt_lt' (by norm_num)]
    have : log (cosh z) < (1.271774 : ℝ) ^ 2 / 2 := by
      rw [log_lt_iff_lt_exp (cosh_pos z)]
      linarith
    linarith

theorem integral_exp_neg_sq_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ^ 2 / 2 ≤ 1) :
    |(∫ t in (0 : ℝ)..x, exp (-t ^ 2 / 2)) - ∑ m ∈ range 14,
        (-1 / 2 : ℝ) ^ m / m.factorial * (x ^ (2 * m + 1) / (2 * m + 1))| ≤
      (x ^ 2 / 2) ^ 14 * (15 / 1220496076800) * x := by
  have hc : ∀ m : ℕ, Continuous fun t : ℝ ↦ (-t ^ 2 / 2) ^ m / (m.factorial : ℝ) :=
    fun m ↦ by fun_prop
  have hP : ∫ t in (0 : ℝ)..x, ∑ m ∈ range 14, (-t ^ 2 / 2) ^ m / (m.factorial : ℝ) =
      ∑ m ∈ range 14, (-1 / 2 : ℝ) ^ m / m.factorial * (x ^ (2 * m + 1) / (2 * m + 1)) := by
    rw [intervalIntegral.integral_finsetSum fun m _ ↦ (hc m).intervalIntegrable 0 x]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have e : (fun t : ℝ ↦ (-t ^ 2 / 2) ^ m / (m.factorial : ℝ)) =
        fun t ↦ (-1 / 2 : ℝ) ^ m / m.factorial * t ^ (2 * m) := by
      funext t
      rw [pow_mul, show -t ^ 2 / 2 = (-1 / 2) * t ^ 2 by ring, mul_pow]
      ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega)]
    push_cast
    ring
  have hb : ∀ t ∈ Ι (0 : ℝ) x, ‖exp (-t ^ 2 / 2) - ∑ m ∈ range 14,
      (-t ^ 2 / 2) ^ m / (m.factorial : ℝ)‖ ≤ (x ^ 2 / 2) ^ 14 * (15 / 1220496076800) := by
    intro t ht
    rw [uIoc_of_le h0] at ht
    have ht2 : |-t ^ 2 / 2| ≤ x ^ 2 / 2 := by
      rw [abs_of_nonpos (by nlinarith [sq_nonneg t])]
      nlinarith [ht.1, ht.2]
    rw [Real.norm_eq_abs]
    refine (abs_exp_sub_sum_fourteen_le (ht2.trans h1)).trans ?_
    gcongr
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hf : Continuous fun t : ℝ ↦ exp (-t ^ 2 / 2) := by fun_prop
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 x)
    ((continuous_finsetSum _ fun m _ ↦ hc m).intervalIntegrable 0 x), hP, sub_zero,
    abs_of_nonneg h0, Real.norm_eq_abs] at hint
  exact hint

theorem normalCDF_eq_integral_exp (x : ℝ) :
    normalCDF x = 1 / 2 + (√(2 * π))⁻¹ * ∫ t in (0 : ℝ)..x, exp (-t ^ 2 / 2) := by
  rw [normalCDF_eq_add]
  unfold normalPDF
  rw [intervalIntegral.integral_const_mul]

theorem sqrt_two_pi_bounds :
    (2.506628274631000 : ℝ) ≤ √(2 * π) ∧ √(2 * π) ≤ 2.506628274631001 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  constructor
  · rw [show (2.506628274631000 : ℝ) = √(2.506628274631000 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by norm_num; linarith)
  · rw [show (2.506628274631001 : ℝ) = √(2.506628274631001 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by norm_num; linarith)

theorem normalCDF_lower_bound : (0.898273 : ℝ) < normalCDF 1.271773 := by
  rw [normalCDF_eq_integral_exp]
  have hI := (abs_sub_le_iff.1 (integral_exp_neg_sq_bounds (x := 1.271773) (by norm_num)
    (by norm_num))).2
  generalize (∫ t in (0 : ℝ)..1.271773, exp (-t ^ 2 / 2)) = I at hI ⊢
  have hlo : (0.998322632567140 : ℝ) ≤ I := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hI
    linarith
  obtain ⟨r1, r2⟩ := sqrt_two_pi_bounds
  have hr : 0 < √(2 * π) := by linarith
  have h3 : (0.998322632567140 : ℝ) / 2.506628274631001 ≤ (√(2 * π))⁻¹ * I := by
    rw [inv_mul_eq_div, div_le_div_iff₀ (by norm_num) hr]
    nlinarith
  have h4 : (0.898273 : ℝ) < 1 / 2 + 0.998322632567140 / 2.506628274631001 := by norm_num
  linarith

theorem normalCDF_upper_bound : normalCDF 1.271774 < (0.898274 : ℝ) := by
  rw [normalCDF_eq_integral_exp]
  have hI := (abs_sub_le_iff.1 (integral_exp_neg_sq_bounds (x := 1.271774) (by norm_num)
    (by norm_num))).1
  generalize (∫ t in (0 : ℝ)..1.271774, exp (-t ^ 2 / 2)) = I at hI ⊢
  have hhi : I ≤ (0.998323078003753 : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hI
    linarith
  obtain ⟨r1, r2⟩ := sqrt_two_pi_bounds
  have hr : 0 < √(2 * π) := by linarith
  have h3 : (√(2 * π))⁻¹ * I ≤ (0.998323078003753 : ℝ) / 2.506628274631000 := by
    rw [inv_mul_eq_div, div_le_div_iff₀ hr (by norm_num)]
    nlinarith
  have h4 : 1 / 2 + (0.998323078003753 : ℝ) / 2.506628274631000 < 0.898274 := by norm_num
  linarith

theorem logCosh_root_numerics {z : ℝ} (hz : 0 < z) (h : 2 * log (cosh z) = z / tanh z) :
    (1.271773 : ℝ) < √(2 * log (cosh z)) ∧ √(2 * log (cosh z)) < 1.271774 ∧
      (0.898273 : ℝ) < cdf (gaussianReal 0 1) √(2 * log (cosh z)) ∧
      cdf (gaussianReal 0 1) √(2 * log (cosh z)) < 0.898274 := by
  obtain ⟨h1, h2⟩ := sqrt_logCosh_root_bounds hz h
  rw [cdf_gaussianReal_zero_one]
  exact ⟨h1, h2, normalCDF_lower_bound.trans (strictMono_normalCDF h1),
    (strictMono_normalCDF h2).trans normalCDF_upper_bound⟩

end B0142
