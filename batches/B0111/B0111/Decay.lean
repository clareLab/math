module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Order.Filter.AtTopBot.Floor

@[expose] public section

noncomputable section

namespace B0111

open Filter Topology Real

theorem pow_le_iff_le_floor_log_div {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : (q : ℝ) ≤ x) (d : ℕ) :
    (q : ℝ) ^ d ≤ x ↔ d ≤ ⌊Real.log x / Real.log q⌋₊ := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hc : 0 < Real.log q := Real.log_pos hq1
  have hx0 : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x / Real.log q :=
    div_nonneg (Real.log_nonneg (by linarith)) hc.le
  rw [Nat.le_floor_iff hlx, le_div_iff₀ hc, ← Real.log_pow,
    Real.log_le_log_iff (by positivity) hx0]

theorem one_le_floor_log_div {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : (q : ℝ) ≤ x) :
    1 ≤ ⌊Real.log x / Real.log q⌋₊ :=
  (pow_le_iff_le_floor_log_div hq hx 1).1 (by simpa using hx)

theorem rpow_le_add_of_mem {t A B a : ℝ} (hA : 0 < A) (hAt : A ≤ t) (htB : t ≤ B) :
    t ^ a ≤ A ^ a + B ^ a := by
  have hA' : 0 ≤ A ^ a := Real.rpow_nonneg hA.le a
  have hB' : 0 ≤ B ^ a := Real.rpow_nonneg (hA.le.trans (hAt.trans htB)) a
  rcases le_or_gt 0 a with ha | ha
  · have := Real.rpow_le_rpow (hA.le.trans hAt) htB ha
    linarith
  · have := Real.rpow_le_rpow_of_nonpos hA hAt ha.le
    linarith

theorem tendsto_decay_bound {c a : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ => ((y * c) ^ a + ((y + 1) * c) ^ a) * Real.exp (61 - c ^ 2 * y / 32))
      atTop (𝓝 0) := by
  set b := c ^ 2 / 32 with hb
  have hb0 : 0 < b := by positivity
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb0).const_mul
    (c ^ a * Real.exp 61)
  have h2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb0).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_id)).const_mul
    (c ^ a * Real.exp 61 * Real.exp b)
  rw [mul_zero] at h1 h2
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  simp only [Function.comp_apply, id]
  symm
  have e1 : Real.exp (61 - c ^ 2 * y / 32) = Real.exp 61 * Real.exp (-b * y) := by
    rw [← Real.exp_add]
    congr 1
    rw [hb]
    ring
  have e2 : Real.exp (-b * y) = Real.exp b * Real.exp (-b * (y + 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.mul_rpow hy hc.le, Real.mul_rpow (by linarith) hc.le, add_mul]
  congr 1
  · rw [e1]
    ring
  · rw [e1, e2]
    ring

theorem floor_log_div_tendsto {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun x : ℝ => (⌊Real.log x / Real.log q⌋₊ : ℝ)) atTop atTop := by
  have hc : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  exact tendsto_natCast_atTop_atTop.comp
    (tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.atTop_div_const hc))

theorem tendsto_log_cpow_mul_of_bound {q : ℕ} (hq : 2 ≤ q) {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, (q : ℝ) ≤ x → ‖f x‖ ≤
      Real.exp (61 - (q : ℝ) ^ ((⌊Real.log x / Real.log q⌋₊ : ℝ) / 4) /
        ⌊Real.log x / Real.log q⌋₊)) (r : ℂ) :
    Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ r * f x) atTop (𝓝 0) := by
  set c := Real.log q with hcdef
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hc : 0 < c := Real.log_pos hq1
  set a := r.re
  set N : ℝ → ℕ := fun x => ⌊Real.log x / c⌋₊ with hN
  refine squeeze_zero_norm' ?_ ((tendsto_decay_bound (a := a) hc).comp (floor_log_div_tendsto hq))
  filter_upwards [eventually_ge_atTop (q : ℝ)] with x hx
  have hN1 : 1 ≤ N x := one_le_floor_log_div hq hx
  have hN1' : (1 : ℝ) ≤ N x := by exact_mod_cast hN1
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlow : (N x : ℝ) * c ≤ Real.log x := by
    have := Nat.floor_le (div_nonneg hlx.le hc.le)
    rwa [le_div_iff₀ hc] at this
  have hup : Real.log x ≤ ((N x : ℝ) + 1) * c := by
    have := Nat.lt_floor_add_one (Real.log x / c)
    rw [div_lt_iff₀ hc] at this
    exact this.le
  have hnorm : ‖(Real.log x : ℂ) ^ r‖ = Real.log x ^ a :=
    Complex.norm_cpow_eq_rpow_re_of_pos hlx r
  have hexp : (q : ℝ) ^ ((N x : ℝ) / 4) / N x ≥ c ^ 2 * N x / 32 := by
    have hpos : 0 < (N x : ℝ) := by linarith
    rw [ge_iff_le, le_div_iff₀ hpos]
    have h1 : (q : ℝ) ^ ((N x : ℝ) / 4) = Real.exp (c * N x / 4) := by
      rw [Real.rpow_def_of_pos (by linarith), hcdef]
      congr 1
      ring
    rw [h1]
    have h2 := Real.quadratic_le_exp_of_nonneg (x := c * N x / 4) (by positivity)
    nlinarith [sq_nonneg (c * N x)]
  simp only [Function.comp_apply]
  rw [norm_mul, hnorm]
  have hfx := hf x hx
  have hb1 : Real.log x ^ a ≤ ((N x : ℝ) * c) ^ a + (((N x : ℝ) + 1) * c) ^ a :=
    rpow_le_add_of_mem (by positivity) hlow hup
  have hb2 : Real.exp (61 - (q : ℝ) ^ ((N x : ℝ) / 4) / N x) ≤
      Real.exp (61 - c ^ 2 * N x / 32) := Real.exp_le_exp.2 (by linarith)
  calc Real.log x ^ a * ‖f x‖ ≤ (((N x : ℝ) * c) ^ a + (((N x : ℝ) + 1) * c) ^ a) *
        Real.exp (61 - c ^ 2 * N x / 32) :=
      mul_le_mul hb1 (hfx.trans hb2) (norm_nonneg _) (by positivity)
    _ = (((N x : ℝ) * c) ^ a + (((N x : ℝ) + 1) * c) ^ a) *
        Real.exp (61 - c ^ 2 * N x / 32) := rfl

end B0111
