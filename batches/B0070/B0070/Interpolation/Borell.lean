module

public import B0070.Interpolation.Monotonicity

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem antitoneOn_semigroupInterpolation {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (γ[n]).real A)
    (hA1 : (γ[n]).real A < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    AntitoneOn (semigroupInterpolation ρ A) (Icc 0 √ρ) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 √ρ)
    (continuousOn_semigroupInterpolation hA hA0 hA1 hρ) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [interior_Icc] at hs
    exact (hasDerivAt_semigroupInterpolation_eq hA hA0 hA1 hρ
      hs).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hs
    rw [(hasDerivAt_semigroupInterpolation_eq hA hA0 hA1 hρ hs).deriv]
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_trans hs.2 (sqrt_lt_one hρ)⟩
    have hsq : s ^ 2 < ρ := by
      have := pow_lt_pow_left₀ hs.2 hs.1.le two_ne_zero
      rwa [Real.sq_sqrt hρ.1.le] at this
    have hI : 0 ≤ ∫ y, interpolationDerivIntegrand ρ s A y ∂γ[n] :=
      integral_nonneg fun y ↦ interpolationDerivIntegrand_nonneg hA hA0 hA1 hs1
        (by nlinarith [hρ.1, hρ.2]) y
    have : 0 ≤ 2 * s * √(1 - ρ) := by have := hs.1; positivity
    nlinarith

theorem sum_sq_gradientOrnsteinUhlenbeck_halfSpace {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (b : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    ∑ i, gradientOrnsteinUhlenbeck s (halfSpace u b) y
        (EuclideanSpace.basisFun (Fin n) ℝ i) ^ 2 =
      s ^ 2 / (1 - s ^ 2) *
        phi (normalQuantile (ornsteinUhlenbeck s ((halfSpace u b).indicator 1) y)) ^ 2 := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have h1 := one_sub_sq_pos hs'
  have hc := Real.sqrt_pos.2 h1
  have hc2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1.le
  set b' := EuclideanSpace.basisFun (Fin n) ℝ
  set Z := (s * ⟪u, y⟫ - b) / √(1 - s ^ 2)
  have hZ : normalQuantile (ornsteinUhlenbeck s ((halfSpace u b).indicator 1) y) = Z := by
    rw [ornsteinUhlenbeck_indicator_halfSpace hu b hs', normalQuantile_normalCdf]
  have hg : ∀ i, gradientOrnsteinUhlenbeck s (halfSpace u b) y (b' i) =
      phi Z * (s * ⟪u, b' i⟫ / √(1 - s ^ 2)) := by
    intro i
    have h1 := hasDerivAt_ornsteinUhlenbeck_line (measurableSet_halfSpace u b) hs' y (b' i)
    have h2 : HasDerivAt (fun θ : ℝ ↦ ornsteinUhlenbeck s ((halfSpace u b).indicator 1)
        (y + θ • b' i)) (phi Z * (s * ⟪u, b' i⟫ / √(1 - s ^ 2))) 0 := by
      simp_rw [ornsteinUhlenbeck_indicator_halfSpace hu b hs']
      have h3 : HasDerivAt (fun θ : ℝ ↦ (s * ⟪u, y + θ • b' i⟫ - b) / √(1 - s ^ 2))
          (s * ⟪u, b' i⟫ / √(1 - s ^ 2)) 0 := by
        have hf : (fun θ : ℝ ↦ (s * ⟪u, y + θ • b' i⟫ - b) / √(1 - s ^ 2)) =
            fun θ ↦ (θ * (s * ⟪u, b' i⟫) + (s * ⟪u, y⟫ - b)) / √(1 - s ^ 2) := by
          ext θ
          rw [inner_add_right, inner_smul_right]
          ring
        rw [hf]
        have := (((hasDerivAt_id' (0 : ℝ)).mul_const (s * ⟪u, b' i⟫)).add_const
          (s * ⟪u, y⟫ - b)).div_const √(1 - s ^ 2)
        simpa using this
      have h4 := (hasDerivAt_normalCdf _).comp (0 : ℝ) h3
      convert h4 using 1
      all_goals (try rfl)
      simp [Z]
    exact h1.unique h2
  simp_rw [hg, hZ]
  rw [show ∑ i, (phi Z * (s * ⟪u, b' i⟫ / √(1 - s ^ 2))) ^ 2 =
      phi Z ^ 2 * (s ^ 2 / √(1 - s ^ 2) ^ 2) * ∑ i, ⟪u, b' i⟫ ^ 2 by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring]
  rw [OrthonormalBasis.sum_sq_inner_left, hu, hc2]
  ring

theorem interpolationDerivIntegrand_halfSpace {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (b ρ : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    interpolationDerivIntegrand ρ s (halfSpace u b) y = 0 := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have h1 := one_sub_sq_pos hs'
  have hs2 : 0 < s ^ 2 := by have := hs.1; positivity
  have hs0 : s ≠ 0 := hs.1.ne'
  unfold interpolationDerivIntegrand
  rw [sum_sq_gradientOrnsteinUhlenbeck_halfSpace hu b hs y]
  have hZ := phi_pos (normalQuantile (ornsteinUhlenbeck s ((halfSpace u b).indicator 1) y))
  have : phi (normalQuantile (ornsteinUhlenbeck s ((halfSpace u b).indicator 1) y)) -
      (1 - s ^ 2) * (s ^ 2 / (1 - s ^ 2) *
        phi (normalQuantile (ornsteinUhlenbeck s ((halfSpace u b).indicator 1) y)) ^ 2) /
        (s ^ 2 * phi (normalQuantile (ornsteinUhlenbeck s ((halfSpace u b).indicator 1) y))) =
      0 := by
    field_simp
    ring
  rw [this, mul_zero, zero_div]

theorem stdGaussian_real_halfSpace_mem_Ioo {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (b : ℝ) : (γ[n]).real (halfSpace u b) ∈ Ioo 0 1 := by
  rw [stdGaussian_real_halfSpace hu]
  exact ⟨by linarith [normalCdf_lt_one b], by linarith [normalCdf_pos b]⟩

theorem semigroupInterpolation_halfSpace {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (b : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    semigroupInterpolation ρ (halfSpace u b) √ρ = semigroupInterpolation ρ (halfSpace u b) 0 := by
  have hm := measurableSet_halfSpace u b
  have hq := stdGaussian_real_halfSpace_mem_Ioo hu b
  have hc := continuousOn_semigroupInterpolation hm hq.1 hq.2 hρ
  have hd : ∀ s ∈ interior (Icc 0 √ρ),
      HasDerivAt (semigroupInterpolation ρ (halfSpace u b)) 0 s := by
    intro s hs
    rw [interior_Icc] at hs
    have h := hasDerivAt_semigroupInterpolation_eq hm hq.1 hq.2 hρ hs
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_trans hs.2 (sqrt_lt_one hρ)⟩
    simp_rw [interpolationDerivIntegrand_halfSpace hu b ρ hs1, integral_zero, mul_zero] at h
    exact h
  have h1 := antitoneOn_of_deriv_nonpos (convex_Icc 0 √ρ) hc
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hd s hs).deriv])
  have h2 := monotoneOn_of_deriv_nonneg (convex_Icc 0 √ρ) hc
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hd s hs).deriv])
  have hmem0 : (0 : ℝ) ∈ Icc 0 √ρ := ⟨le_rfl, Real.sqrt_nonneg _⟩
  have hmem1 : √ρ ∈ Icc 0 √ρ := ⟨Real.sqrt_nonneg _, le_rfl⟩
  exact le_antisymm (h1 hmem0 hmem1 (Real.sqrt_nonneg _)) (h2 hmem0 hmem1 (Real.sqrt_nonneg _))

theorem noiseStability_halfSpace {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (b : ℝ)
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    noiseStability ρ (halfSpace u b) = halfSpaceNoiseStability ρ (1 - normalCdf b) := by
  have hm := measurableSet_halfSpace u b
  rcases eq_or_lt_of_le hρ.1 with h | h
  · rw [← h, noiseStability_zero _ hm, halfSpaceNoiseStability_zero, stdGaussian_real_halfSpace hu]
    exact ⟨by linarith [normalCdf_le_one b], by linarith [normalCdf_nonneg b]⟩
  have hρ' : ρ ∈ Ioo (0 : ℝ) 1 := ⟨h, hρ.2⟩
  rw [← semigroupInterpolation_sqrt hm hρ', semigroupInterpolation_halfSpace hu b hρ',
    semigroupInterpolation_zero hm, stdGaussian_real_halfSpace hu]

theorem noiseStability_le_of_measure_mem_Ioo {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (γ[n]).real A)
    (hA1 : (γ[n]).real A < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    noiseStability ρ A ≤
      halfSpaceNoiseStability ρ ((γ[n]).real A) := by
  rw [← semigroupInterpolation_sqrt hA hρ, ← semigroupInterpolation_zero hA]
  exact antitoneOn_semigroupInterpolation hA hA0 hA1 hρ ⟨le_rfl, Real.sqrt_nonneg _⟩
    ⟨Real.sqrt_nonneg _, le_rfl⟩ (Real.sqrt_nonneg _)

theorem borell_noise_stability {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) =
      (γ[n]).real A) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    noiseStability ρ A ≤ noiseStability ρ (halfSpace u b) := by
  have hq := stdGaussian_real_halfSpace_mem_Ioo hu b
  rw [hb] at hq
  rw [noiseStability_halfSpace hu b hρ, ← stdGaussian_real_halfSpace hu, hb]
  rcases eq_or_lt_of_le hρ.1 with h | h
  · rw [← h, noiseStability_zero _ hA, halfSpaceNoiseStability_zero ⟨hq.1.le, hq.2.le⟩]
  exact noiseStability_le_of_measure_mem_Ioo hA hq.1 hq.2 ⟨h, hρ.2⟩

end B0070
