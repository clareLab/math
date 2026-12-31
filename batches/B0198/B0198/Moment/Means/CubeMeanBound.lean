module

public import Mathlib.Analysis.MeanInequalitiesPow
public import B0198.Moment.Means.Limits

@[expose] public section

namespace B0198.Moment.Means

open Filter Topology

theorem root_le_of_pow_le {m B : ℝ} {n : ℕ} (hm : 0 ≤ m) (hn : n ≠ 0) (h : m ^ n ≤ B) :
    m ≤ B ^ (n⁻¹ : ℝ) :=
  calc m = (m ^ n) ^ (n⁻¹ : ℝ) := (Real.pow_rpow_inv_natCast hm hn).symm
    _ ≤ B ^ (n⁻¹ : ℝ) := Real.rpow_le_rpow (pow_nonneg hm n) h (by positivity)

theorem coloured_mean_root {k : ℕ} {m N T c K : ℝ} (hm : 0 ≤ m) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (hc : 0 ≤ c) (h₁ : m ^ (2 ^ (k + 2)) ≤ N ^ 3 * (T + c)) (h₂ : T ^ (2 ^ k) ≤ K) :
    m ≤ N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) *
      (K ^ (((2 : ℝ) ^ (2 * k + 2))⁻¹) + c ^ (((2 : ℝ) ^ (k + 2))⁻¹)) := by
  have hR : (2 ^ (k + 2) : ℕ) ≠ 0 := by positivity
  have hS : (2 ^ k : ℕ) ≠ 0 := by positivity
  have hRr : (((2 ^ (k + 2) : ℕ) : ℝ))⁻¹ = ((2 : ℝ) ^ (k + 2))⁻¹ := by push_cast; rfl
  have hSr : (((2 ^ k : ℕ) : ℝ))⁻¹ = ((2 : ℝ) ^ k)⁻¹ := by push_cast; rfl
  have step₁ := root_le_of_pow_le hm hR h₁
  rw [hRr, Real.mul_rpow (by positivity) (add_nonneg hT hc)] at step₁
  have hN3 : (N ^ 3) ^ ((2 : ℝ) ^ (k + 2))⁻¹ = N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) := by
    rw [Real.rpow_mul hN]
    norm_cast
  rw [hN3] at step₁
  have hp0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 2))⁻¹ := by positivity
  have hp1 : ((2 : ℝ) ^ (k + 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have step₂ := Real.rpow_add_le_add_rpow hT hc hp0 hp1
  have hTK : T ≤ K ^ ((2 : ℝ) ^ k)⁻¹ := by
    have := root_le_of_pow_le hT hS h₂
    rwa [hSr] at this
  have hK : 0 ≤ K := (pow_nonneg hT _).trans h₂
  have step₃ : T ^ ((2 : ℝ) ^ (k + 2))⁻¹ ≤ K ^ (((2 : ℝ) ^ (2 * k + 2))⁻¹) := by
    calc T ^ ((2 : ℝ) ^ (k + 2))⁻¹ ≤ (K ^ ((2 : ℝ) ^ k)⁻¹) ^ ((2 : ℝ) ^ (k + 2))⁻¹ :=
          Real.rpow_le_rpow hT hTK hp0
      _ = K ^ (((2 : ℝ) ^ (2 * k + 2))⁻¹) := by
          rw [← Real.rpow_mul hK, ← mul_inv, ← pow_add]
          congr 3
          ring
  calc m ≤ N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) * (T + c) ^ ((2 : ℝ) ^ (k + 2))⁻¹ := step₁
    _ ≤ N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) *
        (K ^ (((2 : ℝ) ^ (2 * k + 2))⁻¹) + c ^ (((2 : ℝ) ^ (k + 2))⁻¹)) := by
      exact mul_le_mul_of_nonneg_left (step₂.trans (add_le_add step₃ le_rfl))
        (Real.rpow_nonneg hN _)

theorem eventually_exp_gap (k : ℕ) (C : ℝ) : ∀ᶠ X : ℕ in atTop,
    C * (1 + Real.log (Real.log X)) ^ 2 ≤
      Real.exp (Real.log (Real.log X) ^ (0.35 : ℝ)) / 2 ^ (2 * k + 3) := by
  have hb := tendsto_loglog_atTop
  have hu : Tendsto (fun X : ℕ => Real.log (Real.log X) ^ (0.35 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hb
  have he := (Real.tendsto_exp_div_pow_atTop 6).comp hu
  filter_upwards [hb.eventually_ge_atTop 1, he.eventually_ge_atTop (4 * |C| * 2 ^ (2 * k + 3)),
    hu.eventually_ge_atTop 1] with X h1 h2 h3
  set b := Real.log (Real.log X)
  set u := b ^ (0.35 : ℝ)
  have hu0 : 0 < u ^ 6 := by positivity
  have hbu : b ^ 2 ≤ u ^ 6 := by
    have e1 : u ^ 6 = b ^ ((0.35 : ℝ) * 6) := by
      rw [Real.rpow_mul (by linarith)]
      norm_cast
    have e2 : b ^ 2 = b ^ (2 : ℝ) := by norm_cast
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hexp : 4 * |C| * 2 ^ (2 * k + 3) * u ^ 6 ≤ Real.exp u := by
    have := h2
    simp only [Function.comp] at this
    rwa [le_div_iff₀ hu0] at this
  have h4 : C * (1 + b) ^ 2 ≤ 4 * |C| * u ^ 6 := by
    have hsq : (1 + b) ^ 2 ≤ 4 * b ^ 2 := by nlinarith
    calc C * (1 + b) ^ 2 ≤ |C| * (1 + b) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
      _ ≤ |C| * (4 * b ^ 2) := mul_le_mul_of_nonneg_left hsq (abs_nonneg C)
      _ ≤ |C| * (4 * u ^ 6) := by gcongr
      _ = 4 * |C| * u ^ 6 := by ring
  have h5 : (0 : ℝ) < 2 ^ (2 * k + 3) := by positivity
  rw [le_div_iff₀ h5]
  nlinarith [abs_nonneg C]

end B0198.Moment.Means
