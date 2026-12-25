module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace B0126.LogRatio

open Filter Topology

theorem tendsto_log_natCast : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_inv_natCast : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem tendsto_const_div_log (c : ℝ) : Tendsto (fun k : ℕ => c / Real.log k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_natCast

theorem tendsto_log_log_div_log :
    Tendsto (fun k : ℕ => Real.log (Real.log k) / Real.log k) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_natCast
  refine h.congr fun k => ?_
  simp [Function.comp]

theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at this ⊢
  linarith

theorem log_two_le_log {k : ℕ} (hk : 2 ≤ k) : Real.log 2 ≤ Real.log k :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hk)

theorem natLog_add_two_le {k : ℕ} (hk : 2 ≤ k) : (Nat.log 2 k : ℝ) + 2 ≤ 6 * Real.log k := by
  have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 := half_le_log_two
  have h5 := log_two_le_log hk
  have h6 : (0 : ℝ) ≤ Nat.log 2 k := by positivity
  nlinarith

theorem tendsto_div_mul_log {p : ℝ} {L : ℕ → ℝ}
    (hlow : ∀ k : ℕ, 2 ≤ k → 4 * (k * Real.log k) ≤ L k)
    (hupp : ∀ k : ℕ, 2 ≤ k → L k ≤ Real.log (10 * k) +
      (k + 2) * (2 * (Real.log p + (2 * Real.log k + Real.log ((Nat.log 2 k : ℝ) + 2))))) :
    Tendsto (fun k : ℕ => L k / (k * Real.log k)) atTop (𝓝 4) := by
  set T : ℕ → ℝ := fun k => Real.log 10 / Real.log k * (k : ℝ)⁻¹ + (k : ℝ)⁻¹ +
    2 * (1 + 2 * (k : ℝ)⁻¹) * (Real.log p / Real.log k + 2 + Real.log 6 / Real.log k +
      Real.log (Real.log k) / Real.log k) with hT
  have hlim : Tendsto T atTop (𝓝 4) := by
    have h := (((tendsto_const_div_log (Real.log 10)).mul tendsto_inv_natCast).add
      tendsto_inv_natCast).add ((tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_natCast)) |>.mul
        ((((tendsto_const_div_log (Real.log p)).add (tendsto_const_nhds (x := (2 : ℝ)))).add
          (tendsto_const_div_log (Real.log 6))).add tendsto_log_log_div_log))
    have e : (0 : ℝ) * 0 + 0 + 2 * (1 + 2 * 0) * (0 + 2 + 0 + 0) = 4 := by norm_num
    rw [e] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hl : 0 < Real.log k := lt_of_lt_of_le (by linarith [half_le_log_two]) (log_two_le_log hk)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [le_div_iff₀ (mul_pos hk0 hl)]
    exact hlow k hk
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hl : 0 < Real.log k := lt_of_lt_of_le (by linarith [half_le_log_two]) (log_two_le_log hk)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hF : Real.log ((Nat.log 2 k : ℝ) + 2) ≤ Real.log 6 + Real.log (Real.log k) := by
      rw [← Real.log_mul (by norm_num) hl.ne']
      exact Real.log_le_log (by positivity) (natLog_add_two_le hk)
    have hU := (hupp k hk).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right hF _) _) (by norm_num))
      (by positivity)) _)
    rw [div_le_iff₀ (mul_pos hk0 hl)]
    refine hU.trans (le_of_eq ?_)
    rw [Real.log_mul (by norm_num) hk0.ne']
    simp only [hT]
    field_simp
    ring

theorem tendsto_ratio {L : ℕ → ℝ} (hlow : ∀ k : ℕ, 2 ≤ k → 4 * (k * Real.log k) ≤ L k)
    (hL : Tendsto (fun k : ℕ => L k / (k * Real.log k)) atTop (𝓝 4)) :
    Tendsto (fun k : ℕ => (3 + 88 / Real.log k) / (k + 3) * (L k / Real.log (L k)))
      atTop (𝓝 12) := by
  have hlog : Tendsto (fun k : ℕ => Real.log (L k) / Real.log k) atTop (𝓝 1) := by
    have h := (((hL.log (by norm_num)).div_atTop tendsto_log_natCast).add
      (tendsto_const_nhds (x := (1 : ℝ)))).add tendsto_log_log_div_log
    rw [zero_add, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hl : 0 < Real.log k := lt_of_lt_of_le (by linarith [half_le_log_two]) (log_two_le_log hk)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkl := mul_pos hk0 hl
    have hu : 0 < L k / (k * Real.log k) :=
      div_pos (lt_of_lt_of_le (by positivity) (hlow k hk)) hkl
    have hLk : L k = L k / (k * Real.log k) * (k * Real.log k) := by field_simp
    conv_rhs => rw [hLk]
    rw [Real.log_mul hu.ne' hkl.ne', Real.log_mul hk0.ne' hl.ne']
    field_simp
    ring
  have h := ((((tendsto_const_nhds (x := (3 : ℝ))).add (tendsto_const_div_log 88)).mul
    (tendsto_natCast_div_add_atTop (3 : ℝ))).mul hL).mul (hlog.inv₀ one_ne_zero)
  have e : (3 + 0) * 1 * 4 * (1 : ℝ)⁻¹ = 12 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hl : 0 < Real.log k := lt_of_lt_of_le (by linarith [half_le_log_two]) (log_two_le_log hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL1 : 1 < L k := by
    have h1 : (1 : ℝ) < 4 * (k * Real.log k) := by
      have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have h3 := half_le_log_two
      have h4 := log_two_le_log hk
      nlinarith
    exact h1.trans_le (hlow k hk)
  have hlL : 0 < Real.log (L k) := Real.log_pos hL1
  field_simp

end B0126.LogRatio
