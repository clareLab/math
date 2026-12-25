module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace B0124

open MeasureTheory Real Set Filter Topology

theorem exp_mul_exp_neg_exp_eq (c u : ℝ) :
    exp (c * u) * exp (-exp u) = exp u • (exp u ^ (c - 1) * exp (-exp u)) := by
  rw [smul_eq_mul, ← Real.exp_mul]
  simp only [← exp_add]
  congr 1
  ring

theorem integrable_exp_neg_mul_exp_neg_exp {c : ℝ} (hc : 0 < c) :
    Integrable fun s ↦ exp (-(c * s)) * exp (-exp (-s)) := by
  have h1 : Integrable fun u ↦ exp (c * u) * exp (-exp u) := by
    have h := (integrable_comp_exp (fun y ↦ y ^ (c - 1) * exp (-y))).2
      ((GammaIntegral_convergent hc).congr_fun (fun y _ ↦ mul_comm _ _) measurableSet_Ioi)
    simp only [← exp_mul_exp_neg_exp_eq] at h
    exact h
  have h2 := h1.comp_neg
  refine h2.congr (ae_of_all _ fun s ↦ ?_)
  simp [mul_neg]

theorem integral_exp_neg_mul_exp_neg_exp {c : ℝ} (hc : 0 < c) :
    ∫ s, exp (-(c * s)) * exp (-exp (-s)) = Gamma c := by
  have h1 : ∫ s, exp (-(c * s)) * exp (-exp (-s)) = ∫ u, exp (c * u) * exp (-exp u) := by
    rw [← integral_neg_eq_self (fun u ↦ exp (c * u) * exp (-exp u))]
    congr 1
    ext s
    simp [mul_neg]
  rw [h1]
  simp only [exp_mul_exp_neg_exp_eq]
  rw [integral_comp_exp (fun y ↦ y ^ (c - 1) * exp (-y)), Gamma_eq_integral hc]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  exact mul_comm _ _

theorem one_sub_le_exp_neg (w : ℝ) : 1 - w ≤ exp (-w) := by
  linarith [add_one_le_exp (-w)]

theorem exp_neg_sub_sq_le_one_sub {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 3) :
    exp (-w - w ^ 2) ≤ 1 - w := by
  have hq := quadratic_le_exp_of_nonneg (x := w + w ^ 2) (by positivity)
  have hpos : 0 ≤ 1 - w := by linarith
  have key : 1 ≤ (1 - w) * exp (w + w ^ 2) := by
    have h2 : (1 - w) * (1 + (w + w ^ 2) + (w + w ^ 2) ^ 2 / 2) ≤ (1 - w) * exp (w + w ^ 2) :=
      mul_le_mul_of_nonneg_left hq hpos
    have h3 : 1 ≤ (1 - w) * (1 + (w + w ^ 2) + (w + w ^ 2) ^ 2 / 2) := by
      have h4 : 0 ≤ w ^ 2 * (1 - w - w ^ 2 - w ^ 3) := by
        refine mul_nonneg (sq_nonneg w) ?_
        nlinarith
      nlinarith
    linarith
  have e : exp (-w - w ^ 2) * exp (w + w ^ 2) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  calc exp (-w - w ^ 2) = exp (-w - w ^ 2) * 1 := (mul_one _).symm
    _ ≤ exp (-w - w ^ 2) * ((1 - w) * exp (w + w ^ 2)) :=
        mul_le_mul_of_nonneg_left key (exp_pos _).le
    _ = 1 - w := by
        rw [mul_comm (1 - w), ← mul_assoc, e, one_mul]

theorem tendsto_one_sub_pow {w : ℕ → ℝ} {c : ℝ} (h0 : ∀ k, 0 ≤ w k) (h1 : ∀ k, w k ≤ 1)
    (hw : Tendsto (fun k : ℕ ↦ (k : ℝ) * w k) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ ↦ (1 - w k) ^ (k - 1)) atTop (𝓝 (exp (-c))) := by
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have h := hw.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  have hcast : ∀ᶠ k : ℕ in atTop, ((k - 1 : ℕ) : ℝ) = k - 1 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    push_cast [Nat.cast_sub hk]
    ring
  have hlin : Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) * w k) atTop (𝓝 c) := by
    have h := hw.sub hw0
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hcast] with k hk
    rw [hk]
    ring
  have hquad : Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) * (w k + w k ^ 2)) atTop (𝓝 c) := by
    have h := hlin.add (hlin.mul hw0)
    rw [mul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall fun k ↦ ?_)
    ring
  have hup : Tendsto (fun k : ℕ ↦ exp (-(((k - 1 : ℕ) : ℝ) * w k))) atTop (𝓝 (exp (-c))) :=
    hlin.neg.rexp
  have hlo : Tendsto (fun k : ℕ ↦ exp (-(((k - 1 : ℕ) : ℝ) * (w k + w k ^ 2)))) atTop
      (𝓝 (exp (-c))) := hquad.neg.rexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [hw0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with k hk
    have h := pow_le_pow_left₀ (exp_pos _).le (exp_neg_sub_sq_le_one_sub (h0 k) hk) (k - 1)
    rw [← exp_nat_mul] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    ring
  · refine Eventually.of_forall fun k ↦ ?_
    have h := pow_le_pow_left₀ (by linarith [h1 k]) (one_sub_le_exp_neg (w k)) (k - 1)
    rw [← exp_nat_mul] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    ring

end B0124
