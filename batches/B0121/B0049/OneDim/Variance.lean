module

public import B0049.OneDim.MonotoneRatio
public import B0049.OneDim.Sector
public import B0049.LogConcave.Prekopa

@[expose] public section

namespace B0049

open MeasureTheory Real Set

theorem integral_mul_phi : ∫ t, t * phi t = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ ↦ t * phi t) volume
  simp only [phi_neg, neg_mul, integral_neg] at h
  linarith

theorem integral_sq_mul_phi : ∫ t, t ^ 2 * phi t = 1 := by
  rw [integral_even (f := fun t ↦ t ^ 2 * phi t) (fun x ↦ by simp [phi_neg]),
    integral_Ioi_sq_mul_phi, zero_mul, zero_add, tail_zero]
  norm_num

theorem convexOn_sq_sub (μ : ℝ) : ConvexOn ℝ univ (fun t : ℝ ↦ (t - μ) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this
  nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]

theorem integrable_pow_mul_phi_mul {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ t, 0 ≤ g t)
    (hg1 : ∀ t, g t ≤ 1) (n : ℕ) : Integrable (fun t ↦ t ^ n * (phi t * g t)) := by
  refine Integrable.mono' (integrable_pow_mul_phi n).norm
    (((continuous_pow n).measurable.mul (measurable_phi.mul hg)).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (phi_nonneg t), Real.norm_of_nonneg (hg0 t)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (phi_nonneg t) (hg1 t)) (norm_nonneg _)

theorem variance_le_of_logConcave {g : ℝ → ℝ} (hg : LogConcaveOn univ g)
    (hg1 : ∀ t, g t ≤ 1) (hZ : 0 < ∫ t, phi t * g t) :
    ∫ t, (t - (∫ s, s * (phi s * g s)) / ∫ s, phi s * g s) ^ 2 * (phi t * g t) ≤
      ∫ t, phi t * g t := by
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ hg.1 t (mem_univ t)
  have hgm : Measurable g := hg.measurable
  set Z := ∫ t, phi t * g t
  set μ := (∫ s, s * (phi s * g s)) / Z
  set ρ : ℝ → ℝ := fun t ↦ phi (t - μ)
  set q : ℝ → ℝ := fun t ↦ Z⁻¹ * (exp (μ ^ 2 / 2 + (-μ) * t) * g t)
  have hqρ : ∀ t, q t * ρ t = Z⁻¹ * (phi t * g t) := by
    intro t
    simp only [q, ρ, phi]
    have : exp (μ ^ 2 / 2 + -μ * t) * exp (-(t - μ) ^ 2 / 2) = exp (-t ^ 2 / 2) := by
      rw [← exp_add]
      congr 1
      ring
    calc Z⁻¹ * (exp (μ ^ 2 / 2 + -μ * t) * g t) * ((√(2 * π))⁻¹ * exp (-(t - μ) ^ 2 / 2))
        = Z⁻¹ * ((√(2 * π))⁻¹ * (exp (μ ^ 2 / 2 + -μ * t) * exp (-(t - μ) ^ 2 / 2)) * g t) := by
          ring
      _ = Z⁻¹ * ((√(2 * π))⁻¹ * exp (-t ^ 2 / 2) * g t) := by rw [this]
  have hqlc : LogConcaveOn univ q := by
    have h1 : LogConcaveOn univ (fun t : ℝ ↦ exp (μ ^ 2 / 2 + (-μ) * t)) :=
      logConcaveOn_exp fun x _ y _ l _ _ ↦ by
        simp only [smul_eq_mul]
        nlinarith
    exact (h1.mul hg).const_mul (inv_nonneg.2 hZ.le)
  have hint0 := integrable_pow_mul_phi_mul hgm hg0 hg1 0
  have hint1 := integrable_pow_mul_phi_mul hgm hg0 hg1 1
  have hint2 := integrable_pow_mul_phi_mul hgm hg0 hg1 2
  simp only [pow_zero, one_mul, pow_one] at hint0 hint1
  have hsh : ∀ n : ℕ, Integrable (fun t ↦ (t - μ) ^ n * phi (t - μ)) := fun n ↦
    (integrable_pow_mul_phi n).comp_sub_right μ
  have htρint : Integrable (fun t ↦ t * ρ t) := by
    have h1 : Integrable (fun t : ℝ ↦ (t + μ) * phi t) := by
      have := (integrable_pow_mul_phi 1).add (integrable_phi.const_mul μ)
      refine this.congr (ae_of_all _ fun t ↦ ?_)
      simp only [Pi.add_apply, pow_one]
      ring
    refine (h1.comp_sub_right μ).congr (ae_of_all _ fun t ↦ ?_)
    simp only [ρ, sub_add_cancel]
  have hρ1 : ∫ t, ρ t = 1 := by
    simp only [ρ]
    rw [integral_sub_right_eq_self (fun t ↦ phi t) μ, integral_phi]
  have hρt : ∫ t, t * ρ t = μ := by
    have e : (fun t ↦ t * ρ t) = fun t ↦ (t - μ) * phi (t - μ) + μ * phi (t - μ) := by
      ext t
      simp only [ρ]
      ring
    rw [e, integral_add ((hsh 1).congr (ae_of_all _ fun t ↦ by simp))
      ((integrable_phi.comp_sub_right μ).const_mul μ), integral_const_mul,
      integral_sub_right_eq_self (fun t ↦ t * phi t) μ,
      integral_sub_right_eq_self (fun t ↦ phi t) μ, integral_mul_phi, integral_phi]
    ring
  have hρt2 : ∫ t, (t - μ) ^ 2 * ρ t = 1 := by
    simp only [ρ]
    rw [integral_sub_right_eq_self (fun t ↦ t ^ 2 * phi t) μ, integral_sq_mul_phi]
  have hHq : Integrable (fun t ↦ (t - μ) ^ 2 * (Z⁻¹ * (phi t * g t))) := by
    have := ((hint2.sub (hint1.const_mul (2 * μ))).add (hint0.const_mul (μ ^ 2))).const_mul Z⁻¹
    refine this.congr (ae_of_all _ fun t ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hcross := single_crossing_of_logConcave (I := univ) ordConnected_univ (ρ := ρ) (q := q)
    (H := fun t ↦ (t - μ) ^ 2) (fun t _ ↦ phi_pos _) (hqlc.mono (subset_univ _))
    (convexOn_sq_sub μ)
    (integrable_phi.comp_sub_right μ).integrableOn
    (by simp only [hqρ]; exact (hint0.const_mul _).integrableOn)
    htρint.integrableOn
    (by
      simp only [hqρ]
      exact ((hint1.const_mul Z⁻¹).congr (ae_of_all _ fun t ↦ by beta_reduce; ring)).integrableOn)
    ((hsh 2).integrableOn)
    (by simp only [hqρ]; exact hHq.integrableOn)
    (by
      simp only [hqρ, Measure.restrict_univ]
      rw [integral_const_mul, hρ1, inv_mul_cancel₀ hZ.ne'])
    (Or.inl (by
      simp only [hqρ, Measure.restrict_univ]
      rw [hρt]
      have : (fun t ↦ t * (Z⁻¹ * (phi t * g t))) = fun t ↦ Z⁻¹ * (t * (phi t * g t)) := by
        ext t
        ring
      rw [this, integral_const_mul]
      simp only [μ]
      field_simp))
  simp only [hqρ, Measure.restrict_univ] at hcross
  rw [hρt2] at hcross
  have : (fun t ↦ (t - μ) ^ 2 * (Z⁻¹ * (phi t * g t))) =
      fun t ↦ Z⁻¹ * ((t - μ) ^ 2 * (phi t * g t)) := by
    ext t
    ring
  rw [this, integral_const_mul, inv_mul_le_iff₀ hZ, mul_one] at hcross
  exact hcross

theorem integral_Ioi_pow_mul_exp_neg_div (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∫ t in Ioi 0, t ^ n * exp (-t / μ) = n.factorial * μ ^ (n + 1) := by
  have h := integral_comp_mul_left_Ioi (fun t ↦ t ^ n * exp (-t / μ)) 0 hμ
  rw [mul_zero, smul_eq_mul] at h
  have hG : ∫ x in Ioi (0 : ℝ), x ^ n * exp (-x) = n.factorial := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [show ((n : ℝ) + 1 - 1) = (n : ℝ) by ring, Real.rpow_natCast, mul_comm]
  have e : (fun x ↦ (μ * x) ^ n * exp (-(μ * x) / μ)) = fun x ↦ μ ^ n * (x ^ n * exp (-x)) := by
    ext x
    rw [mul_pow, neg_div, mul_div_cancel_left₀ _ hμ.ne']
    ring
  simp only [e, integral_const_mul, hG] at h
  rw [eq_inv_mul_iff_mul_eq₀ hμ.ne'] at h
  rw [← h]
  ring

theorem integrableOn_pow_mul_exp_neg_div (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t ↦ t ^ n * exp (-t / μ)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_Ioi_pow_mul_exp_neg_div n hμ]
  positivity

theorem integral_eq_Ioi_of_neg {g : ℝ → ℝ} (hgneg : ∀ t, t < 0 → g t = 0) (f : ℝ → ℝ) :
    ∫ t, f t * (phi t * g t) = ∫ t in Ioi 0, f t * (phi t * g t) := by
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := (0 : ℝ)))]
    with t ht
  by_cases h : 0 < t
  · simp [indicator, h]
  · have : t < 0 := lt_of_le_of_ne (not_lt.1 h) (by simpa using ht)
    simp [indicator, h, hgneg t this]

theorem second_moment_le_of_logConcave {g : ℝ → ℝ} (hg : LogConcaveOn univ g)
    (hg1 : ∀ t, g t ≤ 1) (hgneg : ∀ t, t < 0 → g t = 0) (hZ : 0 < ∫ t, phi t * g t) :
    0 < ∫ s, s * (phi s * g s) ∧
      ∫ t, t ^ 2 * (phi t * g t) ≤
        2 * ((∫ s, s * (phi s * g s)) / ∫ s, phi s * g s) ^ 2 * ∫ t, phi t * g t := by
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ hg.1 t (mem_univ t)
  have hgm : Measurable g := hg.measurable
  have hint0 := integrable_pow_mul_phi_mul hgm hg0 hg1 0
  have hint1 := integrable_pow_mul_phi_mul hgm hg0 hg1 1
  have hint2 := integrable_pow_mul_phi_mul hgm hg0 hg1 2
  simp only [pow_zero, one_mul, pow_one] at hint0 hint1
  have hrestr := integral_eq_Ioi_of_neg hgneg
  set Z := ∫ t, phi t * g t
  set m₁ := ∫ s, s * (phi s * g s)
  have hm₁ : 0 < m₁ := by
    have h1 : 0 ≤ m₁ := by
      simp only [m₁]
      rw [hrestr (fun s ↦ s)]
      exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg (le_of_lt ht) (mul_nonneg (phi_nonneg t) (hg0 t))
    rcases h1.lt_or_eq with h | h
    · exact h
    exfalso
    have h2 : ∀ᵐ t ∂volume.restrict (Ioi 0), t * (phi t * g t) = 0 := by
      have := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t (ht : 0 < t) ↦ mul_nonneg ht.le (mul_nonneg (phi_nonneg t) (hg0 t)))
        hint1.integrableOn).1 (by rw [← hrestr (fun s ↦ s)]; exact h.symm)
      filter_upwards [this] with t ht
      exact ht
    have h3 : ∫ t in Ioi 0, phi t * g t = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h2, ae_restrict_mem measurableSet_Ioi] with t ht htI
      rcases mul_eq_zero.1 ht with h | h
      · exact absurd h (ne_of_gt htI)
      · exact h
    have := hrestr (fun _ ↦ 1)
    simp only [one_mul] at this
    rw [← this] at h3
    exact absurd h3 hZ.ne'
  refine ⟨hm₁, ?_⟩
  set μ := m₁ / Z
  have hμ : 0 < μ := div_pos hm₁ hZ
  set ρ : ℝ → ℝ := fun t ↦ μ⁻¹ * exp (-t / μ)
  set q : ℝ → ℝ := fun t ↦ (μ * Z⁻¹) * (exp (t / μ) * (phi t * g t))
  have hqρ : ∀ t, q t * ρ t = Z⁻¹ * (phi t * g t) := by
    intro t
    simp only [q, ρ]
    have : exp (t / μ) * exp (-t / μ) = 1 := by
      rw [← exp_add]
      simp [neg_div]
    calc μ * Z⁻¹ * (exp (t / μ) * (phi t * g t)) * (μ⁻¹ * exp (-t / μ))
        = (μ * μ⁻¹) * Z⁻¹ * (exp (t / μ) * exp (-t / μ)) * (phi t * g t) := by ring
      _ = Z⁻¹ * (phi t * g t) := by rw [this, mul_inv_cancel₀ hμ.ne']; ring
  have hqlc : LogConcaveOn (Ioi 0) q := by
    have h1 : LogConcaveOn univ (fun t : ℝ ↦ exp (t / μ)) :=
      logConcaveOn_exp fun x _ y _ l _ _ ↦ by
        simp only [smul_eq_mul]
        rw [le_iff_eq_or_lt]
        left
        ring
    exact ((h1.mul (logConcaveOn_phi.mul hg)).const_mul
      (mul_nonneg hμ.le (inv_nonneg.2 hZ.le))).mono (subset_univ _)
  have hE := fun n ↦ integrableOn_pow_mul_exp_neg_div n hμ
  have hEv := fun n ↦ integral_Ioi_pow_mul_exp_neg_div n hμ
  have hρi : ∀ n : ℕ, IntegrableOn (fun t ↦ t ^ n * ρ t) (Ioi 0) := fun n ↦ by
    have h : IntegrableOn (fun t ↦ μ⁻¹ * (t ^ n * exp (-t / μ))) (Ioi 0) := (hE n).const_mul μ⁻¹
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [ρ]
    ring
  have hρv : ∀ n : ℕ, ∫ t in Ioi 0, t ^ n * ρ t = n.factorial * μ ^ n := by
    intro n
    have : (fun t ↦ t ^ n * ρ t) = fun t ↦ μ⁻¹ * (t ^ n * exp (-t / μ)) := by
      ext t
      simp only [ρ]
      ring
    rw [this, integral_const_mul, hEv n, pow_succ]
    field_simp
  have hcross := single_crossing_of_logConcave (I := Ioi 0) ordConnected_Ioi (ρ := ρ) (q := q)
    (H := fun t ↦ t ^ 2) (fun t _ ↦ mul_pos (inv_pos.2 hμ) (exp_pos _)) hqlc
    ((convexOn_sq_sub 0).subset (subset_univ _) (convex_Ioi 0) |>.congr fun t _ ↦ by simp)
    (by simpa using hρi 0)
    (by simp only [hqρ]; exact (hint0.const_mul _).integrableOn)
    (by simpa using hρi 1)
    (by
      simp only [hqρ]
      exact ((hint1.const_mul Z⁻¹).congr (ae_of_all _ fun t ↦ by beta_reduce; ring)).integrableOn)
    (hρi 2)
    (by
      simp only [hqρ]
      exact ((hint2.const_mul Z⁻¹).congr (ae_of_all _ fun t ↦ by beta_reduce; ring)).integrableOn)
    (by
      simp only [hqρ]
      have := hρv 0
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one] at this
      rw [this, integral_const_mul]
      have h0 := hrestr (fun _ ↦ 1)
      simp only [one_mul] at h0
      rw [← h0]
      exact inv_mul_cancel₀ hZ.ne')
    (Or.inl (by
      simp only [hqρ]
      have := hρv 1
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at this
      rw [this]
      have e : (fun t ↦ t * (Z⁻¹ * (phi t * g t))) = fun t ↦ Z⁻¹ * (t * (phi t * g t)) := by
        ext t
        ring
      rw [e, integral_const_mul, ← hrestr (fun s ↦ s)]
      simp only [μ, m₁]
      field_simp))
  have h2 := hρv 2
  simp only [Nat.factorial_two, Nat.cast_ofNat] at h2
  rw [h2] at hcross
  have e : (fun t ↦ t ^ 2 * (Z⁻¹ * (phi t * g t))) = fun t ↦ Z⁻¹ * (t ^ 2 * (phi t * g t)) := by
    ext t
    ring
  simp only [hqρ] at hcross
  rw [e, integral_const_mul, ← hrestr (fun s ↦ s ^ 2), inv_mul_le_iff₀ hZ] at hcross
  calc ∫ t, t ^ 2 * (phi t * g t) ≤ Z * (2 * μ ^ 2) := hcross
    _ = 2 * μ ^ 2 * Z := by ring

end B0049
