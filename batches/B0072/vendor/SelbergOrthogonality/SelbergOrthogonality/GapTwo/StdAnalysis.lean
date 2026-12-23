module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

namespace Selberg.GapTwo.Std

theorem norm_deriv_le_of_ball {f : ℂ → ℂ} {s : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall s r)) (hM : ∀ z ∈ closedBall s r, ‖f z‖ ≤ M) :
    ‖deriv f s‖ ≤ M / r :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ⟨hf.mono ball_subset_closedBall, hf.continuousOn.mono closure_ball_subset_closedBall⟩
    fun z hz => hM z (sphere_subset_closedBall hz)

theorem differentiableOn_integral_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → α → ℂ} {b : α → ℝ} (hb : Integrable b μ)
    (hmeas : ∀ s ∈ U, AEStronglyMeasurable (F s) μ)
    (hdiff : ∀ v, DifferentiableOn ℂ (fun s => F s v) U)
    (hbound : ∀ s ∈ U, ∀ v, ‖F s v‖ ≤ b v) :
    DifferentiableOn ℂ (fun s => ∫ v, F s v ∂μ) U := by
  intro s₀ hs₀
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
  set r := R / 3 with hr
  have hr0 : 0 < r := by positivity
  have hball : closedBall s₀ (2 * r) ⊆ U := fun z hz =>
    hRU (lt_of_le_of_lt (mem_closedBall.mp hz) (by rw [hr]; linarith))
  have hderiv_bound : ∀ s ∈ ball s₀ r, ∀ v, ‖deriv (fun s => F s v) s‖ ≤ b v / r := by
    intro s hs v
    have hsub : closedBall s r ⊆ U := fun z hz => hball (by
      rw [mem_closedBall] at hz ⊢
      have := mem_ball.mp hs
      linarith [dist_triangle z s s₀])
    exact norm_deriv_le_of_ball hr0 ((hdiff v).mono hsub) fun z hz => hbound z (hsub hz) v
  have hhas : ∀ s ∈ ball s₀ r, ∀ v, HasDerivAt (fun s => F s v) (deriv (fun s => F s v) s) s := by
    intro s hs v
    have hsU : s ∈ U := hball (ball_subset_closedBall (ball_subset_ball (by linarith) hs))
    exact ((hdiff v).differentiableAt (hU.mem_nhds hsU)).hasDerivAt
  set t : ℕ → ℂ := fun n => ((r / ((n : ℝ) + 2) : ℝ) : ℂ) with htdef
  have htpos : ∀ n : ℕ, 0 < r / ((n : ℝ) + 2) := fun n => by positivity
  have ht0 : ∀ n, t n ≠ 0 := fun n => Complex.ofReal_ne_zero.mpr (htpos n).ne'
  have htU : ∀ n, s₀ + t n ∈ U := by
    intro n
    refine hball (mem_closedBall.mpr ?_)
    rw [dist_eq_norm, add_sub_cancel_left, htdef, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (htpos n), div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ht0 n⟩
    have h1 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine Tendsto.div_atTop tendsto_const_nhds ?_
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    rw [Complex.ofReal_zero] at h2
    exact h2
  have hmeas' : AEStronglyMeasurable (fun v => deriv (fun s => F s v) s₀) μ := by
    have hlim : ∀ v, Tendsto (fun n : ℕ => (t n)⁻¹ * (F (s₀ + t n) v - F s₀ v))
        atTop (𝓝 (deriv (fun s => F s v) s₀)) := by
      intro v
      have h := (hhas s₀ (mem_ball_self hr0) v).tendsto_slope_zero
      exact (h.comp ht).congr fun n => by simp [smul_eq_mul]
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ((hmeas _ (htU n)).sub (hmeas s₀ hs₀)).const_mul _) (Eventually.of_forall hlim)
  have hint : Integrable (F s₀) μ :=
    hb.mono' (hmeas s₀ hs₀) (Eventually.of_forall fun v => hbound s₀ hs₀ v)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := fun s v => deriv (fun s => F s v) s) (x₀ := s₀) (bound := fun v => b v / r)
    (ball_mem_nhds s₀ hr0)
    (Filter.eventually_of_mem (hU.mem_nhds hs₀) fun s hs => hmeas s hs) hint hmeas'
    (Eventually.of_forall fun v s hs => hderiv_bound s hs v) (hb.div_const r)
    (Eventually.of_forall fun v s hs => hhas s hs v)
  exact key.2.differentiableAt.differentiableWithinAt

theorem std_integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-(c * |t|))) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(c * |t|))) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun t ht => ?_) measurableSet_Iic
    rw [abs_of_nonpos ht]; ring_nf
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-(c * |t|))) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    rw [abs_of_pos ht]; ring_nf
  have := h1.union h2
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at this

theorem poly_le_exp {c B : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ B ≤ M * Real.exp (c * x) := by
  obtain ⟨N, hN⟩ := exists_nat_ge B
  refine ⟨N.factorial * (1 / c) ^ N * Real.exp c, by positivity, fun x hx => ?_⟩
  have h1 : (1 + x) ^ B ≤ (1 + x) ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hN
  have h2 := Real.pow_div_factorial_le_exp (c * (1 + x)) (by positivity) N
  refine h1.trans ?_
  rw [Real.rpow_natCast]
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  rw [div_le_iff₀ hf, mul_pow] at h2
  have h3 : (1 + x) ^ N = (1 / c) ^ N * (c ^ N * (1 + x) ^ N) := by
    rw [← mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  have h4 : Real.exp (c * (1 + x)) = Real.exp c * Real.exp (c * x) := by
    rw [← Real.exp_add]; ring_nf
  rw [h4] at h2
  rw [h3]
  calc (1 / c) ^ N * (c ^ N * (1 + x) ^ N) ≤ (1 / c) ^ N * (Real.exp c * Real.exp (c * x) * N.factorial) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = N.factorial * (1 / c) ^ N * Real.exp c * Real.exp (c * x) := by ring

theorem std_integrable_poly_exp {c B : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (1 + |t|) ^ B * Real.exp (-(c * |t|))) := by
  obtain ⟨M, hM, hle⟩ := poly_le_exp (B := B) (c := c / 2) (by positivity)
  have hcont : Continuous fun t : ℝ => (1 + |t|) ^ B * Real.exp (-(c * |t|)) :=
    ((by fun_prop : Continuous fun t : ℝ => 1 + |t|).rpow_const fun t => Or.inl (by positivity)).mul
      (by fun_prop)
  refine ((std_integrable_exp_neg_abs (c := c / 2) (by positivity)).const_mul M).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (1 + |t|) ^ B * Real.exp (-(c * |t|)) ≤ M * Real.exp (c / 2 * |t|) * Real.exp (-(c * |t|)) :=
        mul_le_mul_of_nonneg_right (hle |t| (abs_nonneg t)) (by positivity)
    _ = M * Real.exp (-(c / 2 * |t|)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem mul_ofReal_cpow (z x : ℂ) {r : ℝ} (hr : 0 < r) : (z * r) ^ x = z ^ x * (r : ℂ) ^ x := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simp [Complex.zero_cpow hx]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz hr'), Complex.cpow_def_of_ne_zero hz,
    Complex.cpow_def_of_ne_zero hr', Complex.log_mul_ofReal r hr z hz, ← Complex.exp_add,
    Complex.ofReal_log hr.le]
  ring_nf

theorem differentiableOn_integral_of_dominated_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → α → ℂ} {b : α → ℝ} (hb : Integrable b μ)
    (hmeas : ∀ s ∈ U, AEStronglyMeasurable (F s) μ)
    (hdiff : ∀ v, DifferentiableOn ℂ (fun s => F s v) U)
    (hbound : ∀ᵐ v ∂μ, ∀ s ∈ U, ‖F s v‖ ≤ b v) :
    DifferentiableOn ℂ (fun s => ∫ v, F s v ∂μ) U := by
  intro s₀ hs₀
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
  set r := R / 3 with hr
  have hr0 : 0 < r := by positivity
  have hball : closedBall s₀ (2 * r) ⊆ U := fun z hz =>
    hRU (lt_of_le_of_lt (mem_closedBall.mp hz) (by rw [hr]; linarith))
  have hderiv_bound : ∀ᵐ v ∂μ, ∀ s ∈ ball s₀ r, ‖deriv (fun s => F s v) s‖ ≤ b v / r := by
    filter_upwards [hbound] with v hv s hs
    have hsub : closedBall s r ⊆ U := fun z hz => hball (by
      rw [mem_closedBall] at hz ⊢
      have := mem_ball.mp hs
      linarith [dist_triangle z s s₀])
    exact norm_deriv_le_of_ball hr0 ((hdiff v).mono hsub) fun z hz => hv z (hsub hz)
  have hhas : ∀ s ∈ ball s₀ r, ∀ v, HasDerivAt (fun s => F s v) (deriv (fun s => F s v) s) s := by
    intro s hs v
    have hsU : s ∈ U := hball (ball_subset_closedBall (ball_subset_ball (by linarith) hs))
    exact ((hdiff v).differentiableAt (hU.mem_nhds hsU)).hasDerivAt
  set t : ℕ → ℂ := fun n => ((r / ((n : ℝ) + 2) : ℝ) : ℂ) with htdef
  have htpos : ∀ n : ℕ, 0 < r / ((n : ℝ) + 2) := fun n => by positivity
  have ht0 : ∀ n, t n ≠ 0 := fun n => Complex.ofReal_ne_zero.mpr (htpos n).ne'
  have htU : ∀ n, s₀ + t n ∈ U := by
    intro n
    refine hball (mem_closedBall.mpr ?_)
    rw [dist_eq_norm, add_sub_cancel_left, htdef, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (htpos n), div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ht0 n⟩
    have h1 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine Tendsto.div_atTop tendsto_const_nhds ?_
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    rw [Complex.ofReal_zero] at h2
    exact h2
  have hmeas' : AEStronglyMeasurable (fun v => deriv (fun s => F s v) s₀) μ := by
    have hlim : ∀ v, Tendsto (fun n : ℕ => (t n)⁻¹ * (F (s₀ + t n) v - F s₀ v))
        atTop (𝓝 (deriv (fun s => F s v) s₀)) := by
      intro v
      have h := (hhas s₀ (mem_ball_self hr0) v).tendsto_slope_zero
      exact (h.comp ht).congr fun n => by simp [smul_eq_mul]
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ((hmeas _ (htU n)).sub (hmeas s₀ hs₀)).const_mul _) (Eventually.of_forall hlim)
  have hint : Integrable (F s₀) μ :=
    hb.mono' (hmeas s₀ hs₀) (by filter_upwards [hbound] with v hv; exact hv s₀ hs₀)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := fun s v => deriv (fun s => F s v) s) (x₀ := s₀) (bound := fun v => b v / r)
    (ball_mem_nhds s₀ hr0)
    (Filter.eventually_of_mem (hU.mem_nhds hs₀) fun s hs => hmeas s hs) hint hmeas'
    hderiv_bound (hb.div_const r)
    (Eventually.of_forall fun v s hs => hhas s hs v)
  exact key.2.differentiableAt.differentiableWithinAt

end Selberg.GapTwo.Std
