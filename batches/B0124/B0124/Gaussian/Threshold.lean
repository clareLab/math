module

public import B0124.Gaussian.Tail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem gaussianTail_pos (z : ℝ) : 0 < gaussianTail z := by
  have h0 : ∀ y : ℝ, 0 ≤ y → 0 < gaussianTail y := fun y hy ↦ by
    have h := phi_le_mul_gaussianTail hy
    have hp := phi_pos y
    rcases (gaussianTail_nonneg y).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at h
      linarith
  rcases le_or_gt 0 z with hz | hz
  · exact h0 z hz
  · exact (h0 0 le_rfl).trans_le (antitone_gaussianTail hz.le)

theorem gaussianTail_zero : gaussianTail 0 = 1 / 2 := by
  rw [gaussianTail_eq_half_sub]
  simp

theorem exists_gaussianTail_eq {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    ∃ b, 0 ≤ b ∧ gaussianTail b = q := by
  have hM0 : (0 : ℝ) ≤ 1 / (2 * q) := by positivity
  have hM : gaussianTail (1 / (2 * q)) ≤ q := by
    have h := gaussianTail_le_half_div (x := 1 / (2 * q)) (by positivity)
    have e : 1 / (2 * (1 / (2 * q))) = q := by field_simp
    rwa [e] at h
  obtain ⟨b, hb, hbq⟩ := intermediate_value_Icc' hM0 continuous_gaussianTail.continuousOn
    ⟨hM, by rw [gaussianTail_zero]; exact hq⟩
  exact ⟨b, hb.1, hbq⟩

theorem le_gaussianTail_add {x y : ℝ} (hy : y ≤ 0) :
    exp (-(x * y) - y ^ 2 / 2) * gaussianTail x ≤ gaussianTail (x + y) := by
  rw [gaussianTail_eq, gaussianTail_eq, ← setIntegral_Ioi_comp_add, ← integral_const_mul]
  refine setIntegral_mono_on (integrable_phi.const_mul _).integrableOn ?_ measurableSet_Ioi
    fun s hs ↦ ?_
  · exact (integrable_phi.comp_add_right y).integrableOn
  · have hs' : x < s := hs
    rw [phi_eq_mul_exp s (s + y), mul_comm (phi s)]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (phi_nonneg s)
    nlinarith

theorem phi_div_one_add_le_gaussianTail {x : ℝ} (hx : 0 ≤ x) :
    phi x / (1 + x) ≤ gaussianTail x := by
  rw [div_le_iff₀ (by linarith)]
  have := phi_le_mul_gaussianTail hx
  linarith [mul_comm (1 + x) (gaussianTail x)]

theorem phi_div_sq_eq_exp (b s : ℝ) (hb : b ≠ 0) :
    phi (b + s / b) / phi b = exp (-s - s ^ 2 / b ^ 2 / 2) := by
  rw [phi_eq_mul_exp b (b + s / b), mul_div_right_comm, div_self (phi_pos b).ne', one_mul]
  congr 1
  field_simp
  ring

theorem gaussianTail_add_div_le {b s : ℝ} (hb : 0 < b) (hx : 0 < b + s / b) :
    gaussianTail (b + s / b) / gaussianTail b ≤
      (b⁻¹ + 1) / (1 + s * b⁻¹ ^ 2) * exp (-s - s ^ 2 * b⁻¹ ^ 2 / 2) := by
  have h1 := gaussianTail_le_phi_div hx
  have h2 := phi_div_one_add_le_gaussianTail hb.le
  have hT := gaussianTail_pos b
  have hpb := phi_pos b
  have hpx := phi_pos (b + s / b)
  have e1 := phi_div_sq_eq_exp b s hb.ne'
  have hden : 0 < 1 + s * b⁻¹ ^ 2 := by
    have : 1 + s * b⁻¹ ^ 2 = (b + s / b) / b := by field_simp
    rw [this]
    positivity
  have e2 : (b⁻¹ + 1) / (1 + s * b⁻¹ ^ 2) * exp (-s - s ^ 2 * b⁻¹ ^ 2 / 2) =
      (phi (b + s / b) / (b + s / b)) / (phi b / (1 + b)) := by
    have e3 : exp (-s - s ^ 2 * b⁻¹ ^ 2 / 2) = phi (b + s / b) / phi b := by
      rw [e1]
      congr 1
      field_simp
    rw [e3]
    field_simp
  rw [e2]
  exact div_le_div₀ (div_nonneg hpx.le hx.le) h1 (by positivity) h2

theorem le_gaussianTail_add_div {b s : ℝ} (hb : 0 < b) (hx : 0 < b + s / b) :
    1 / (b⁻¹ + 1 + s * b⁻¹ ^ 2) * exp (-s - s ^ 2 * b⁻¹ ^ 2 / 2) ≤
      gaussianTail (b + s / b) / gaussianTail b := by
  have h1 := phi_div_one_add_le_gaussianTail hx.le
  have h2 := gaussianTail_le_phi_div hb
  have hT := gaussianTail_pos b
  have hpb := phi_pos b
  have hpx := phi_pos (b + s / b)
  have e1 := phi_div_sq_eq_exp b s hb.ne'
  have hden : 0 < b⁻¹ + 1 + s * b⁻¹ ^ 2 := by
    have : b⁻¹ + 1 + s * b⁻¹ ^ 2 = (1 + (b + s / b)) / b := by field_simp; ring
    rw [this]
    positivity
  have e2 : 1 / (b⁻¹ + 1 + s * b⁻¹ ^ 2) * exp (-s - s ^ 2 * b⁻¹ ^ 2 / 2) =
      (phi (b + s / b) / (1 + (b + s / b))) / (phi b / b) := by
    have e3 : exp (-s - s ^ 2 * b⁻¹ ^ 2 / 2) = phi (b + s / b) / phi b := by
      rw [e1]
      congr 1
      field_simp
    rw [e3]
    field_simp
    ring
  rw [e2]
  exact div_le_div₀ (gaussianTail_nonneg _) h1 (by positivity) h2

theorem eventually_add_div_pos (s : ℝ) : ∀ᶠ b : ℝ in atTop, 0 < b ∧ 0 < b + s / b := by
  filter_upwards [eventually_gt_atTop (1 + |s|)] with b hb
  have hb0 : 0 < b := by linarith [abs_nonneg s]
  refine ⟨hb0, ?_⟩
  have h1 : -|s| ≤ s / b := by
    rw [le_div_iff₀ hb0]
    nlinarith [neg_abs_le s, abs_nonneg s]
  linarith

theorem tendsto_gaussianTail_add_div_div (s : ℝ) :
    Tendsto (fun b ↦ gaussianTail (b + s / b) / gaussianTail b) atTop (𝓝 (exp (-s))) := by
  have hu : Tendsto (fun b : ℝ ↦ b⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hE : Tendsto (fun b : ℝ ↦ exp (-s - s ^ 2 * b⁻¹ ^ 2 / 2)) atTop (𝓝 (exp (-s))) := by
    have h := ((tendsto_const_nhds (x := -s)).sub
      (((tendsto_const_nhds (x := s ^ 2)).mul (hu.pow 2)).div_const 2)).rexp
    simpa using h
  have hup : Tendsto (fun b : ℝ ↦ (b⁻¹ + 1) / (1 + s * b⁻¹ ^ 2) *
      exp (-s - s ^ 2 * b⁻¹ ^ 2 / 2)) atTop (𝓝 (exp (-s))) := by
    have h := ((hu.add (tendsto_const_nhds (x := (1 : ℝ)))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := s)).mul (hu.pow 2)))
      (show (1 : ℝ) + s * 0 ^ 2 ≠ 0 by simp)).mul hE
    simpa using h
  have hlo : Tendsto (fun b : ℝ ↦ 1 / (b⁻¹ + 1 + s * b⁻¹ ^ 2) *
      exp (-s - s ^ 2 * b⁻¹ ^ 2 / 2)) atTop (𝓝 (exp (-s))) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).div
      ((hu.add (tendsto_const_nhds (x := (1 : ℝ)))).add
        ((tendsto_const_nhds (x := s)).mul (hu.pow 2)))
      (show (0 : ℝ) + 1 + s * 0 ^ 2 ≠ 0 by simp)).mul hE
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_add_div_pos s] with b hb
    exact le_gaussianTail_add_div hb.1 hb.2
  · filter_upwards [eventually_add_div_pos s] with b hb
    exact gaussianTail_add_div_le hb.1 hb.2

theorem one_le_phi_div_mul_gaussianTail {b : ℝ} (hb : 0 < b) :
    1 ≤ phi b / (b * gaussianTail b) := by
  have h := gaussianTail_le_phi_div hb
  have hT := gaussianTail_pos b
  rw [le_div_iff₀ (by positivity), one_mul]
  rwa [le_div_iff₀ hb, mul_comm] at h

theorem phi_div_mul_gaussianTail_le {b : ℝ} (hb : 0 < b) :
    phi b / (b * gaussianTail b) ≤ 1 + b⁻¹ := by
  have h := phi_div_one_add_le_gaussianTail hb.le
  have hT := gaussianTail_pos b
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by linarith)] at h
  have e : (1 + b⁻¹) * (b * gaussianTail b) = gaussianTail b * (1 + b) := by
    field_simp
    ring
  rw [e]
  exact h

theorem tendsto_phi_div_mul_gaussianTail :
    Tendsto (fun b ↦ phi b / (b * gaussianTail b)) atTop (𝓝 1) := by
  have hu : Tendsto (fun b : ℝ ↦ 1 + b⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with b hb
    exact one_le_phi_div_mul_gaussianTail hb
  · filter_upwards [eventually_gt_atTop 0] with b hb
    exact phi_div_mul_gaussianTail_le hb

theorem log_phi (b : ℝ) : log (phi b) = -(b ^ 2 / 2) - log (2 * π) / 2 := by
  have h2 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  rw [phi, log_mul (inv_pos.2 h2).ne' (exp_pos _).ne', log_exp, log_inv,
    Real.log_sqrt (by positivity)]
  ring

theorem neg_log_gaussianTail_bounds {b : ℝ} (hb : 1 ≤ b) :
    b ^ 2 / 2 + log (2 * π) / 2 + log b ≤ -log (gaussianTail b) ∧
      -log (gaussianTail b) ≤ b ^ 2 / 2 + log (2 * π) / 2 + log (1 + b) := by
  have hb0 : 0 < b := by linarith
  have hT := gaussianTail_pos b
  have hp := phi_pos b
  constructor
  · have h := gaussianTail_le_phi_div hb0
    have h2 := log_le_log hT h
    rw [log_div hp.ne' hb0.ne', log_phi] at h2
    linarith
  · have h := phi_div_one_add_le_gaussianTail hb0.le
    have h2 := log_le_log (by positivity) h
    rw [log_div hp.ne' (by linarith), log_phi] at h2
    linarith

theorem tendsto_sq_sub_neg_log_gaussianTail :
    Tendsto (fun b ↦ b ^ 2 - 2 * -log (gaussianTail b) + log (-log (gaussianTail b)) +
      log (4 * π)) atTop (𝓝 0) := by
  set c : ℝ := log (2 * π) / 2 with hc
  have hc0 : 0 < c := by
    have : 1 < 2 * π := by linarith [pi_gt_three]
    have := log_pos this
    rw [hc]
    linarith
  have h4π : log (4 * π) = log 2 + 2 * c := by
    rw [hc, show (4 : ℝ) * π = 2 * (2 * π) by ring, log_mul (by norm_num) (by positivity)]
    ring
  have hδ : ∀ b : ℝ, 1 ≤ b → 0 ≤ -log (gaussianTail b) - (b ^ 2 / 2 + c + log b) ∧
      -log (gaussianTail b) - (b ^ 2 / 2 + c + log b) ≤ b⁻¹ := fun b hb ↦ by
    have hb0 : 0 < b := by linarith
    obtain ⟨h1, h2⟩ := neg_log_gaussianTail_bounds hb
    refine ⟨by rw [hc]; linarith, ?_⟩
    have h3 : log (1 + b) - log b ≤ b⁻¹ := by
      rw [← log_div (by linarith) hb0.ne']
      have := log_le_sub_one_of_pos (show 0 < (1 + b) / b by positivity)
      have e : (1 + b) / b - 1 = b⁻¹ := by field_simp; ring
      linarith
    rw [hc] at *
    linarith
  have hδt : Tendsto (fun b ↦ -log (gaussianTail b) - (b ^ 2 / 2 + c + log b)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero (𝕜 := ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with b hb
      exact (hδ b hb).1
    · filter_upwards [eventually_ge_atTop 1] with b hb
      exact (hδ b hb).2
  have hq : Tendsto (fun b ↦ 2 * -log (gaussianTail b) / b ^ 2) atTop (𝓝 1) := by
    have hu := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have hlo : Tendsto (fun b : ℝ ↦ 1 + 2 * c * b⁻¹ ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := 2 * c)).mul (hu.pow 2))
    have hup : Tendsto (fun b : ℝ ↦ 1 + (2 * c + 2) * b⁻¹ ^ 2 + 2 * b⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := 2 * c + 2)).mul (hu.pow 2))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hu)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with b hb
      have hb0 : 0 < b := by linarith
      obtain ⟨h1, -⟩ := hδ b hb
      have hl : 0 ≤ log b := log_nonneg hb
      rw [le_div_iff₀ (by positivity)]
      have e : (1 + 2 * c * b⁻¹ ^ 2) * b ^ 2 = b ^ 2 + 2 * c := by field_simp
      rw [e]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with b hb
      have hb0 : 0 < b := by linarith
      obtain ⟨-, h2⟩ := hδ b hb
      have hl : log b ≤ b := by
        have := log_le_sub_one_of_pos hb0
        linarith
      have hbi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
      rw [div_le_iff₀ (by positivity)]
      have e : (1 + (2 * c + 2) * b⁻¹ ^ 2 + 2 * b⁻¹) * b ^ 2 = b ^ 2 + 2 * c + 2 + 2 * b := by
        field_simp
        ring
      rw [e]
      linarith
  have hlog : Tendsto (fun b ↦ log (2 * -log (gaussianTail b) / b ^ 2)) atTop (𝓝 0) := by
    have := ((continuousAt_log one_ne_zero).tendsto).comp hq
    rw [log_one] at this
    exact this
  have hsum := hlog.sub (hδt.const_mul 2)
  rw [show (0 : ℝ) - 2 * 0 = 0 by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  have hb0 : 0 < b := by linarith
  obtain ⟨h1, -⟩ := neg_log_gaussianTail_bounds hb
  have hL : 0 < -log (gaussianTail b) := by
    have := log_nonneg hb
    have : 0 < log (2 * π) / 2 := by rw [← hc]; exact hc0
    nlinarith
  rw [log_div (by positivity) (by positivity), log_mul (by norm_num) hL.ne', log_pow, h4π]
  push_cast
  ring

end B0124
