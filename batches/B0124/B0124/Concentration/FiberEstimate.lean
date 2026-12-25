module

public import B0124.Concentration.FiberTransport

@[expose] public section

namespace B0124

open B0070 (ornsteinUhlenbeck noiseStability halfSpace)

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}

theorem integral_inner_sq_stdGaussian (hu : ‖u‖ = 1) :
    Integrable (fun y ↦ ⟪u, y⟫ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
    ∫ y, ⟪u, y⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 1 := by
  refine ⟨(B0070.memLp_inner_stdGaussian u 2 (by simp)).integrable_sq, ?_⟩
  have h := B0070.integral_inner_mul_inner_stdGaussian u u
  rw [real_inner_self_eq_norm_sq, hu, one_pow] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun y ↦ sq _)

theorem integral_correlatedQuadraticForm_inner (hu : ‖u‖ = 1) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ρ ^ 2 * ⟪u, p.1⟫ ^ 2 - 2 * ρ * (⟪u, p.1⟫ * ⟪u, ρ • p.1 + √(1 - ρ ^ 2) • p.2⟫) +
        ρ ^ 2 * ⟪u, ρ • p.1 + √(1 - ρ ^ 2) • p.2⟫ ^ 2)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∧
    ∫ p, (ρ ^ 2 * ⟪u, p.1⟫ ^ 2 - 2 * ρ * (⟪u, p.1⟫ * ⟪u, ρ • p.1 + √(1 - ρ ^ 2) • p.2⟫) +
        ρ ^ 2 * ⟪u, ρ • p.1 + √(1 - ρ ^ 2) • p.2⟫ ^ 2)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) =
      0 := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  obtain ⟨hg2, Ig2⟩ := integral_inner_sq_stdGaussian (n := n) hu
  have hgm : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪u, y⟫ := by fun_prop
  have hg1 : Integrable (fun y ↦ ⟪u, y⟫) γ := B0070.integrable_inner_stdGaussian u
  have i1 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪u, p.1⟫ ^ 2) (γ.prod γ) := integrable_comp_fst_stdGaussian hg2
  have i2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪u, ρ • p.1 + √(1 - ρ ^ 2) • p.2⟫ ^ 2) (γ.prod γ) := integrable_comp_correlated hg2 hρ
  have i3 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪u, p.1⟫ * ⟪u, ρ • p.1 + √(1 - ρ ^ 2) • p.2⟫) (γ.prod γ) :=
    integrable_mul_comp_correlated hgm hgm hg2 hg2 hρ
  have i4 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪u, p.1⟫ * ⟪u, p.2⟫) (γ.prod γ) := hg1.mul_prod hg1
  have I1 : ∫ p, ⟪u, p.1⟫ ^ 2 ∂(γ.prod γ) = 1 := by
    rw [integral_comp_fst_stdGaussian (hgm.pow_const 2), Ig2]
  have I2 : ∫ p, ⟪u, ρ • p.1 + √(1 - ρ ^ 2) • p.2⟫ ^ 2 ∂(γ.prod γ) = 1 := by
    rw [integral_comp_correlated (hgm.pow_const 2) hρ, Ig2]
  have I4 : ∫ p, ⟪u, p.1⟫ * ⟪u, p.2⟫ ∂(γ.prod γ) = 0 := by
    rw [integral_prod_mul (fun y ↦ ⟪u, y⟫) (fun y ↦ ⟪u, y⟫), B0070.integral_inner_stdGaussian,
      zero_mul]
  have I3 : ∫ p, ⟪u, p.1⟫ * ⟪u, ρ • p.1 + √(1 - ρ ^ 2) • p.2⟫ ∂(γ.prod γ) = ρ := by
    have e : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ⟪u, p.1⟫ * ⟪u, ρ • p.1 + √(1 - ρ ^ 2) • p.2⟫ =
          ρ * ⟪u, p.1⟫ ^ 2 + √(1 - ρ ^ 2) * (⟪u, p.1⟫ * ⟪u, p.2⟫) := fun p ↦ by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    rw [integral_congr_ae (ae_of_all _ e), integral_add (i1.const_mul _) (i4.const_mul _),
      integral_const_mul, integral_const_mul, I1, I4]
    ring
  have i13 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ρ ^ 2 * ⟪u, p.1⟫ ^ 2 - 2 * ρ * (⟪u, p.1⟫ * ⟪u, ρ • p.1 + √(1 - ρ ^ 2) • p.2⟫))
      (γ.prod γ) := (i1.const_mul _).sub (i3.const_mul _)
  refine ⟨i13.add (i2.const_mul _), ?_⟩
  rw [integral_add i13 (i2.const_mul _), integral_sub (i1.const_mul _) (i3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, I1, I2, I3]
  ring

theorem sq_le_of_mem_subset {ρ θ b₀ L s : ℝ} (hρ : ρ < 0) (hb₀ : 0 < b₀)
    (hθρ : -4 * ρ / (1 - ρ) ≤ 1 + θ) (hL : 0 ≤ L) (hs : θ * b₀ ≤ s) :
    s ^ 2 ≤ b₀ ^ 2 - -4 * ρ / (1 - ρ) * (b₀ * (b₀ - s)) -
      (1 + θ - -4 * ρ / (1 - ρ)) * L * {t : ℝ | t < b₀ - L / b₀}.indicator 1 s +
      (Ioi b₀).indicator (fun t ↦ t ^ 2 - b₀ ^ 2) s := by
  have hα : 0 ≤ -4 * ρ / (1 - ρ) := div_nonneg (by linarith) (by linarith)
  set α := -4 * ρ / (1 - ρ)
  set β := 1 + θ - α
  have hβ : 0 ≤ β := by simp only [β]; linarith
  have hLb : 0 ≤ L / b₀ := div_nonneg hL hb₀.le
  rcases lt_or_ge b₀ s with hsb | hsb
  · have h1 : s ∉ {t : ℝ | t < b₀ - L / b₀} := by
      simp only [mem_ofPred_eq, not_lt]
      linarith
    rw [indicator_of_notMem h1, indicator_of_mem (show s ∈ Ioi b₀ from hsb)]
    nlinarith [mul_nonneg hα (mul_nonneg hb₀.le (by linarith : (0 : ℝ) ≤ s - b₀))]
  · rw [indicator_of_notMem (show s ∉ Ioi b₀ from not_lt.2 hsb)]
    have hd : 0 ≤ b₀ - s := by linarith
    have hkey : (α + β) * (b₀ * (b₀ - s)) ≤ b₀ ^ 2 - s ^ 2 := by
      have e : α + β = 1 + θ := by simp only [β]; ring
      rw [e]
      nlinarith [mul_nonneg hd (by nlinarith : (0 : ℝ) ≤ s - θ * b₀)]
    by_cases hdeep : s ∈ {t : ℝ | t < b₀ - L / b₀}
    · rw [indicator_of_mem hdeep, Pi.one_apply, mul_one]
      have h2 : L ≤ b₀ * (b₀ - s) := by
        have : L / b₀ < b₀ - s := by simp only [mem_ofPred_eq] at hdeep; linarith
        rw [div_lt_iff₀ hb₀] at this
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
    · rw [indicator_of_notMem hdeep, mul_zero]
      nlinarith [mul_nonneg hβ (mul_nonneg hb₀.le hd)]

theorem integral_comp_inner_of_norm_eq_one (hu : ‖u‖ = 1) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    ∫ y, ψ ⟪u, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = ∫ t, ψ t ∂gaussianReal 0 1 := by
  rw [integral_comp_inner u hψ.stronglyMeasurable, hu]
  simp only [one_mul]

theorem setIntegral_inner_sq_le {ρ θ b₀ L : ℝ} (hρ : ρ < 0) (hu : ‖u‖ = 1)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hb₀ : 1 ≤ b₀)
    (hθρ : -4 * ρ / (1 - ρ) ≤ 1 + θ) (hL : 0 ≤ L)
    (hpb : gaussianTail b₀ = (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hsub : A ⊆ {y | θ * b₀ ≤ ⟪u, y⟫}) :
    ∫ y in A, ⟪u, y⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      b₀ ^ 2 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A -
        -4 * ρ / (1 - ρ) *
          ∫ y in A, b₀ * (b₀ - ⟪u, y⟫) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) -
        (1 + θ - -4 * ρ / (1 - ρ)) * L *
          (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | ⟪u, y⟫ < b₀ - L / b₀}) +
        2 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
  have hb0 : 0 < b₀ := by linarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = (Ioi b₀).indicator (fun t ↦ t ^ 2 - b₀ ^ 2) := ⟨_, rfl⟩
  have hψm : Measurable ψ := by
    rw [hψ]
    exact (by fun_prop : Measurable fun t : ℝ ↦ t ^ 2 - b₀ ^ 2).indicator measurableSet_Ioi
  have hψ0 : ∀ t, 0 ≤ ψ t := fun t ↦ by
    rw [hψ]
    refine indicator_nonneg (fun t ht ↦ ?_) t
    have : b₀ < t := ht
    nlinarith
  have hψle : ∀ t, ψ t ≤ t ^ 2 := fun t ↦ by
    by_cases ht : t ∈ Ioi b₀
    · rw [hψ, indicator_of_mem ht]
      nlinarith
    · rw [hψ, indicator_of_notMem ht]
      positivity
  have hum : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪u, y⟫ := by fun_prop
  obtain ⟨hg2, -⟩ := integral_inner_sq_stdGaussian (n := n) hu
  have hψint : Integrable (fun y ↦ ψ ⟪u, y⟫) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    hg2.mono' (hψm.comp hum).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 _)]
      exact hψle _)
  have hψA : ∫ y in A, ψ ⟪u, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      2 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
    refine (setIntegral_le_integral hψint (ae_of_all _ fun y ↦ hψ0 _)).trans ?_
    rw [integral_comp_inner_of_norm_eq_one hu hψm, hψ, ← hpb]
    exact integral_indicator_Ioi_sq_sub_le hb0
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n)) with hγ
  set α := -4 * ρ / (1 - ρ) with hα
  set c := (1 + θ - α) * L with hc
  set D : Set (EuclideanSpace ℝ (Fin n)) := {y | ⟪u, y⟫ < b₀ - L / b₀} with hD
  have hDm : MeasurableSet D := measurableSet_lt hum measurable_const
  have hlin : Integrable (fun y ↦ b₀ * (b₀ - ⟪u, y⟫)) γ :=
    ((integrable_const b₀).sub (B0070.integrable_inner_stdGaussian u)).const_mul b₀
  have hdi : Integrable (fun y ↦ c * D.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y) γ :=
    ((integrable_const (1 : ℝ)).indicator hDm).const_mul c
  have i1 : Integrable (fun y ↦ b₀ ^ 2 - α * (b₀ * (b₀ - ⟪u, y⟫))) γ :=
    (integrable_const (b₀ ^ 2)).sub (hlin.const_mul α)
  have i2 : Integrable (fun y ↦ b₀ ^ 2 - α * (b₀ * (b₀ - ⟪u, y⟫)) -
      c * D.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y) γ := i1.sub hdi
  have i3 : Integrable (fun y ↦ b₀ ^ 2 - α * (b₀ * (b₀ - ⟪u, y⟫)) -
      c * D.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y + ψ ⟪u, y⟫) γ := i2.add hψint
  have hmono : ∫ y in A, ⟪u, y⟫ ^ 2 ∂γ ≤ ∫ y in A, (b₀ ^ 2 - α * (b₀ * (b₀ - ⟪u, y⟫)) -
      c * D.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y + ψ ⟪u, y⟫) ∂γ := by
    refine setIntegral_mono_on hg2.integrableOn i3.integrableOn hA fun y hy ↦ ?_
    have h : ⟪u, y⟫ ^ 2 ≤ b₀ ^ 2 - α * (b₀ * (b₀ - ⟪u, y⟫)) -
        c * {t : ℝ | t < b₀ - L / b₀}.indicator (1 : ℝ → ℝ) ⟪u, y⟫ +
        (Ioi b₀).indicator (fun t ↦ t ^ 2 - b₀ ^ 2) ⟪u, y⟫ :=
      sq_le_of_mem_subset hρ hb0 hθρ hL (hsub hy)
    have e : D.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y =
        {t : ℝ | t < b₀ - L / b₀}.indicator (1 : ℝ → ℝ) ⟪u, y⟫ := by
      by_cases hy' : ⟪u, y⟫ < b₀ - L / b₀
      · rw [indicator_of_mem (show y ∈ D from hy'), indicator_of_mem (show ⟪u, y⟫ ∈
          {t : ℝ | t < b₀ - L / b₀} from hy')]
        rfl
      · rw [indicator_of_notMem (show y ∉ D from hy'), indicator_of_notMem (show ⟪u, y⟫ ∉
          {t : ℝ | t < b₀ - L / b₀} from hy')]
    rw [e, hψ]
    exact h
  have hval : ∫ y in A, (b₀ ^ 2 - α * (b₀ * (b₀ - ⟪u, y⟫)) -
      c * D.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y + ψ ⟪u, y⟫) ∂γ =
      b₀ ^ 2 * γ.real A - α * ∫ y in A, b₀ * (b₀ - ⟪u, y⟫) ∂γ - c * γ.real (A ∩ D) +
        ∫ y in A, ψ ⟪u, y⟫ ∂γ := by
    rw [integral_add i2.integrableOn hψint.integrableOn,
      integral_sub i1.integrableOn hdi.integrableOn,
      integral_sub (integrable_const (b₀ ^ 2)).integrableOn (hlin.const_mul α).integrableOn,
      setIntegral_const, smul_eq_mul]
    simp only [integral_const_mul]
    rw [integral_indicator_one hDm, measureReal_restrict_apply hDm, inter_comm D A]
    ring
  rw [hc] at hval hmono
  linarith [hmono, hval, hψA]

theorem mul_integral_mul_log_sub_le (hu : ‖u‖ = 1) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {b₀ θ : ℝ} (hb₀ : 1 ≤ b₀) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hpb : gaussianTail b₀ = (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hsub : A ⊆ {y | θ * b₀ ≤ ⟪u, y⟫}) {x : (ℝ ∙ u)ᗮ → ℝ}
    (hxdef : ∀ w, x w = (gaussianReal 0 1).real
      {t : ℝ | t • u + (w : EuclideanSpace ℝ (Fin n)) ∈ A} /
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hx : IsBoundedProbabilityDensity (stdGaussian (ℝ ∙ u)ᗮ) x) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real A *
        ∫ w, x w * log (x w) ∂stdGaussian (ℝ ∙ u)ᗮ -
      (log (2 / θ) + θ⁻¹) * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ≤
      ∫ y in A, b₀ * (b₀ - ⟪u, y⟫) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n)) with hγ
  set p := γ.real A with hpdef
  have hp : 0 < p := by rw [← hpb]; exact gaussianTail_pos b₀
  have hp0 : p ≠ 0 := hp.ne'
  set K := log (2 / θ) + θ⁻¹ with hK
  have hf : Integrable (A.indicator fun y ↦ b₀ * (b₀ - ⟪u, y⟫)) γ :=
    (((integrable_const b₀).sub (B0070.integrable_inner_stdGaussian u)).const_mul b₀).indicator
      hA
  have hι : Measurable fun q : ℝ × (ℝ ∙ u)ᗮ ↦ q.1 • u + (q.2 : EuclideanSpace ℝ (Fin n)) := by
    fun_prop
  have hf' : Integrable (fun q : ℝ × (ℝ ∙ u)ᗮ ↦ A.indicator (fun y ↦ b₀ * (b₀ - ⟪u, y⟫))
      (q.1 • u + (q.2 : EuclideanSpace ℝ (Fin n))))
      ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
    have h := hf
    rw [hγ, stdGaussian_split u hu] at h
    exact (integrable_map_measure h.aestronglyMeasurable hι.aemeasurable).1 h
  rw [← integral_indicator hA, (integral_split u hu hf).1]
  have hpt : ∀ w : (ℝ ∙ u)ᗮ, p * (x w * log (x w)) - K * (p * x w) ≤
      ∫ t, A.indicator (fun y ↦ b₀ * (b₀ - ⟪u, y⟫))
        (t • u + (w : EuclideanSpace ℝ (Fin n))) ∂gaussianReal 0 1 := by
    intro w
    have hBm : MeasurableSet {t : ℝ | t • u + (w : EuclideanSpace ℝ (Fin n)) ∈ A} :=
      (by fun_prop : Measurable fun t : ℝ ↦ t • u + (w : EuclideanSpace ℝ (Fin n))) hA
    have e : (fun t ↦ A.indicator (fun y ↦ b₀ * (b₀ - ⟪u, y⟫))
        (t • u + (w : EuclideanSpace ℝ (Fin n)))) =
        {t : ℝ | t • u + (w : EuclideanSpace ℝ (Fin n)) ∈ A}.indicator
          (fun t ↦ b₀ * (b₀ - t)) := by
      funext t
      by_cases ht : t • u + (w : EuclideanSpace ℝ (Fin n)) ∈ A
      · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ {t : ℝ |
          t • u + (w : EuclideanSpace ℝ (Fin n)) ∈ A} from ht), inner_smul_add_coe hu]
      · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ {t : ℝ |
          t • u + (w : EuclideanSpace ℝ (Fin n)) ∈ A} from ht)]
    rw [e, integral_indicator hBm]
    have hBθ : {t : ℝ | t • u + (w : EuclideanSpace ℝ (Fin n)) ∈ A} ⊆ Ici (θ * b₀) :=
      fun t ht ↦ by
        have h := hsub ht
        simp only [mem_ofPred_eq, inner_smul_add_coe hu] at h
        exact h
    have h := setIntegral_fiber_ge hb₀ hθ hθ1 hBm hBθ
    have hm : (gaussianReal 0 1).real {t : ℝ | t • u + (w : EuclideanSpace ℝ (Fin n)) ∈ A} =
        p * x w := by
      rw [hxdef w, mul_div_cancel₀ _ hp0]
    rw [hm, hpb] at h
    have e2 : p * x w / p = x w := by rw [mul_comm, mul_div_cancel_right₀ _ hp0]
    rw [e2] at h
    calc p * (x w * log (x w)) - K * (p * x w) = p * x w * log (x w) - K * (p * x w) := by
          ring
      _ ≤ _ := h
  have hlowint : Integrable (fun w ↦ p * (x w * log (x w)) - K * (p * x w))
      (stdGaussian (ℝ ∙ u)ᗮ) :=
    (hx.integrable_mul_log.const_mul p).sub ((hx.integrable.const_mul p).const_mul K)
  calc p * ∫ w, x w * log (x w) ∂stdGaussian (ℝ ∙ u)ᗮ - K * p
      = ∫ w, (p * (x w * log (x w)) - K * (p * x w)) ∂stdGaussian (ℝ ∙ u)ᗮ := by
        rw [integral_sub (hx.integrable_mul_log.const_mul p)
          ((hx.integrable.const_mul p).const_mul K), integral_const_mul, integral_const_mul,
          integral_const_mul, hx.2.2.2]
        ring
    _ ≤ _ := integral_mono hlowint hf'.integral_prod_right hpt

theorem sq_norm_integral_le_of_setIntegral_inner_le {A : Set (EuclideanSpace ℝ (Fin n))}
    (hp : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    {T S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hTm : Measurable T)
    (hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map T =
      ENNReal.ofReal ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A)⁻¹ •
        (stdGaussian (EuclideanSpace ℝ (Fin n))).restrict A)
    (hS : Integrable S (stdGaussian (EuclideanSpace ℝ (Fin n)))) (hSu : ∀ y, ⟪u, S y⟫ = 0)
    (hST : ∀ e y, ⟪u, e⟫ = 0 → ⟪e, S y⟫ = ⟪e, T y⟫ - ⟪e, y⟫) {M : ℝ}
    (hM : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ⟪u, v⟫ = 0 →
      ∫ y in A, ⟪v, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
        M * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A) :
    ‖∫ y, S y ∂stdGaussian (EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ M ^ 2 := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n)) with hγ
  set p := γ.real A with hpdef
  set v₀ := ∫ y, S y ∂γ with hv₀
  have hv₀u : ⟪u, v₀⟫ = 0 := by
    rw [hv₀, ← integral_inner hS]
    simp only [hSu, integral_zero]
  rcases eq_or_ne v₀ 0 with hv | hv
  · rw [hv, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg M
  set e := ‖v₀‖⁻¹ • v₀ with hedef
  have hne : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
  have heu : ⟪u, e⟫ = 0 := by rw [hedef, real_inner_smul_right, hv₀u, mul_zero]
  have hev : ⟪e, v₀⟫ = ‖v₀‖ := by
    rw [hedef, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have heS : ∀ y, ⟪e, S y⟫ = ⟪e, T y⟫ - ⟪e, y⟫ := fun y ↦ hST e y heu
  have hTe : Integrable (fun y ↦ ⟪e, T y⟫) γ :=
    integrable_comp_of_map_eq hTm hmap (by fun_prop) (B0070.integrable_inner_stdGaussian e)
  have hval : ‖v₀‖ = p⁻¹ * ∫ y in A, ⟪e, y⟫ ∂γ := by
    rw [← hev, hv₀, ← integral_inner hS]
    simp only [heS]
    rw [integral_sub hTe (B0070.integrable_inner_stdGaussian e),
      B0070.integral_inner_stdGaussian, sub_zero]
    exact integral_comp_of_map_eq hTm (inv_nonneg.2 hp.le) hmap
      (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪e, y⟫).aestronglyMeasurable
  have hle : ‖v₀‖ ≤ M := by
    rw [hval]
    have := mul_le_mul_of_nonneg_left (hM e he heu) (inv_nonneg.2 hp.le)
    rwa [mul_comm M p, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul] at this
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

theorem integral_correlatedQuadraticForm_sub_ge_of_fiber {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 0)
    (hu : ‖u‖ = 1) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hp : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    {T S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hTm : Measurable T)
    (hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map T =
      ENNReal.ofReal ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A)⁻¹ •
        (stdGaussian (EuclideanSpace ℝ (Fin n))).restrict A)
    (hSm : Measurable S)
    (hSint : Integrable (fun y ↦ ‖S y‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n))))
    (hSu : ∀ y, ⟪u, S y⟫ = 0) (hTdec : ∀ y, T y = (y + S y) + (⟪u, T y⟫ - ⟪u, y⟫) • u) :
    ∫ z, (correlatedQuadraticForm ρ z.1 (ρ • z.1 + √(1 - ρ ^ 2) • z.2) -
        correlatedQuadraticForm ρ (z.1 + S z.1)
          (ρ • z.1 + √(1 - ρ ^ 2) • z.2 + S (ρ • z.1 + √(1 - ρ ^ 2) • z.2)))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) -
      2 * (ρ ^ 2 - ρ) * ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A)⁻¹ *
        ∫ y in A, ⟪u, y⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ∫ z, (correlatedQuadraticForm ρ z.1 (ρ • z.1 + √(1 - ρ ^ 2) • z.2) -
        correlatedQuadraticForm ρ (T z.1) (T (ρ • z.1 + √(1 - ρ ^ 2) • z.2)))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n)) with hγ
  set p := γ.real A with hpdef
  have hρI : ρ ∈ Icc (-1 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le.trans zero_le_one⟩
  have hpt : ∀ y z : EuclideanSpace ℝ (Fin n),
      (correlatedQuadraticForm ρ y z - correlatedQuadraticForm ρ (y + S y) (z + S z)) +
        (ρ ^ 2 * ⟪u, y⟫ ^ 2 - 2 * ρ * (⟪u, y⟫ * ⟪u, z⟫) + ρ ^ 2 * ⟪u, z⟫ ^ 2) -
        (ρ ^ 2 - ρ) * (⟪u, T y⟫ ^ 2 + ⟪u, T z⟫ ^ 2) ≤
      correlatedQuadraticForm ρ y z - correlatedQuadraticForm ρ (T y) (T z) := by
    intro y z
    have h := correlatedQuadraticForm_add_smul hu ρ (y + S y) (z + S z)
      (⟪u, T y⟫ - ⟪u, y⟫) (⟪u, T z⟫ - ⟪u, z⟫)
    rw [← hTdec y, ← hTdec z] at h
    have e1 : ⟪u, y + S y⟫ = ⟪u, y⟫ := by rw [inner_add_right, hSu, add_zero]
    have e2 : ⟪u, z + S z⟫ = ⟪u, z⟫ := by rw [inner_add_right, hSu, add_zero]
    rw [e1, e2] at h
    rw [h]
    nlinarith [mul_nonneg (neg_nonneg.2 hρ.2.le) (sq_nonneg (⟪u, T y⟫ - ⟪u, T z⟫))]
  have hgm : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪u, y⟫ ^ 2 := by fun_prop
  obtain ⟨hg2, -⟩ := integral_inner_sq_stdGaussian (n := n) hu
  have hTg : Integrable (fun y ↦ ⟪u, T y⟫ ^ 2) γ := integrable_comp_of_map_eq hTm hmap hgm hg2
  have IT : ∫ y, ⟪u, T y⟫ ^ 2 ∂γ = p⁻¹ * ∫ y in A, ⟪u, y⟫ ^ 2 ∂γ :=
    integral_comp_of_map_eq hTm (inv_nonneg.2 hp.le) hmap hgm.aestronglyMeasurable
  have hTg1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪u, T z.1⟫ ^ 2) (γ.prod γ) := integrable_comp_fst_stdGaussian hTg
  have hTg2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪u, T (ρ • z.1 + √(1 - ρ ^ 2) • z.2)⟫ ^ 2) (γ.prod γ) :=
    integrable_comp_correlated hTg hρI
  have IT1 : ∫ z, ⟪u, T z.1⟫ ^ 2 ∂(γ.prod γ) = ∫ y, ⟪u, T y⟫ ^ 2 ∂γ :=
    integral_comp_fst_stdGaussian (hgm.comp hTm)
  have IT2 : ∫ z, ⟪u, T (ρ • z.1 + √(1 - ρ ^ 2) • z.2)⟫ ^ 2 ∂(γ.prod γ) =
      ∫ y, ⟪u, T y⟫ ^ 2 ∂γ := integral_comp_correlated (hgm.comp hTm) hρI
  obtain ⟨hQ1, IQ1⟩ := integral_correlatedQuadraticForm_inner hu hρI
  obtain ⟨hJ1, -⟩ := integral_correlatedQuadraticForm_sub_add_ge hρ hSm hSint
  have hG := (integral_correlatedQuadraticForm_sub_ge hρ hTm
    (integrable_norm_sub_sq_of_map_eq hTm hmap)).1
  have hJQ : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (correlatedQuadraticForm ρ z.1 (ρ • z.1 + √(1 - ρ ^ 2) • z.2) -
        correlatedQuadraticForm ρ (z.1 + S z.1)
          (ρ • z.1 + √(1 - ρ ^ 2) • z.2 + S (ρ • z.1 + √(1 - ρ ^ 2) • z.2))) +
      (ρ ^ 2 * ⟪u, z.1⟫ ^ 2 - 2 * ρ * (⟪u, z.1⟫ * ⟪u, ρ • z.1 + √(1 - ρ ^ 2) • z.2⟫) +
        ρ ^ 2 * ⟪u, ρ • z.1 + √(1 - ρ ^ 2) • z.2⟫ ^ 2)) (γ.prod γ) := hJ1.add hQ1
  have hGG : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (ρ ^ 2 - ρ) * (⟪u, T z.1⟫ ^ 2 + ⟪u, T (ρ • z.1 + √(1 - ρ ^ 2) • z.2)⟫ ^ 2)) (γ.prod γ) :=
    (hTg1.add hTg2).const_mul _
  have hlow : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (correlatedQuadraticForm ρ z.1 (ρ • z.1 + √(1 - ρ ^ 2) • z.2) -
        correlatedQuadraticForm ρ (z.1 + S z.1)
          (ρ • z.1 + √(1 - ρ ^ 2) • z.2 + S (ρ • z.1 + √(1 - ρ ^ 2) • z.2))) +
      (ρ ^ 2 * ⟪u, z.1⟫ ^ 2 - 2 * ρ * (⟪u, z.1⟫ * ⟪u, ρ • z.1 + √(1 - ρ ^ 2) • z.2⟫) +
        ρ ^ 2 * ⟪u, ρ • z.1 + √(1 - ρ ^ 2) • z.2⟫ ^ 2) -
      (ρ ^ 2 - ρ) * (⟪u, T z.1⟫ ^ 2 + ⟪u, T (ρ • z.1 + √(1 - ρ ^ 2) • z.2)⟫ ^ 2))
      (γ.prod γ) := hJQ.sub hGG
  have hI := integral_mono hlow hG fun z ↦ hpt z.1 (ρ • z.1 + √(1 - ρ ^ 2) • z.2)
  have hval : ∫ z, ((correlatedQuadraticForm ρ z.1 (ρ • z.1 + √(1 - ρ ^ 2) • z.2) -
        correlatedQuadraticForm ρ (z.1 + S z.1)
          (ρ • z.1 + √(1 - ρ ^ 2) • z.2 + S (ρ • z.1 + √(1 - ρ ^ 2) • z.2))) +
      (ρ ^ 2 * ⟪u, z.1⟫ ^ 2 - 2 * ρ * (⟪u, z.1⟫ * ⟪u, ρ • z.1 + √(1 - ρ ^ 2) • z.2⟫) +
        ρ ^ 2 * ⟪u, ρ • z.1 + √(1 - ρ ^ 2) • z.2⟫ ^ 2) -
      (ρ ^ 2 - ρ) * (⟪u, T z.1⟫ ^ 2 + ⟪u, T (ρ • z.1 + √(1 - ρ ^ 2) • z.2)⟫ ^ 2))
      ∂(γ.prod γ) =
      ∫ z, (correlatedQuadraticForm ρ z.1 (ρ • z.1 + √(1 - ρ ^ 2) • z.2) -
        correlatedQuadraticForm ρ (z.1 + S z.1)
          (ρ • z.1 + √(1 - ρ ^ 2) • z.2 + S (ρ • z.1 + √(1 - ρ ^ 2) • z.2))) ∂(γ.prod γ) -
      2 * (ρ ^ 2 - ρ) * p⁻¹ * ∫ y in A, ⟪u, y⟫ ^ 2 ∂γ := by
    rw [integral_sub hJQ hGG, integral_add hJ1 hQ1, IQ1, integral_const_mul,
      integral_add hTg1 hTg2, IT1, IT2, IT]
    ring
  linarith [hI, hval]

theorem mul_two_mul_one_sub_sq_eq {ρ : ℝ} (h1 : 1 + ρ ≠ 0) (h2 : 1 - ρ ≠ 0)
    (B a c δ m L : ℝ) :
    (ρ / (1 + ρ) * B + -ρ / (1 + ρ) * a * L * δ - -ρ / (1 - ρ) * m - -ρ / (1 + ρ) * (c + 2)) *
        (2 * (1 - ρ ^ 2)) =
      -(2 * -ρ * (1 + ρ) * m) - 2 * (ρ ^ 2 - ρ) * (B + c - a * L * δ + 2) := by
  have hA : (1 + ρ) * (1 + ρ)⁻¹ = 1 := mul_inv_cancel₀ h1
  have hB : (1 - ρ) * (1 - ρ)⁻¹ = 1 := mul_inv_cancel₀ h2
  linear_combination (2 * (1 - ρ) * (ρ * B - ρ * a * L * δ + ρ * (c + 2))) * hA +
    (2 * (1 + ρ) * ρ * m) * hB

theorem sq_mul_exp_le_of_quadratic_bounds {ρ p b₀ θ L M X Y q D N V J G S K : ℝ}
    (hρ : ρ ∈ Ioo (-1 : ℝ) 0) (hp : 0 < p)
    (hsq : X ≤ b₀ ^ 2 * p - -4 * ρ / (1 - ρ) * Y - (1 + θ - -4 * ρ / (1 - ρ)) * L * q + 2 * p)
    (hhalf : p * D - K * p ≤ Y) (hV : V ≤ M ^ 2)
    (hI : J - 2 * (ρ ^ 2 - ρ) * p⁻¹ * X ≤ G)
    (hJ : -(4 * ρ ^ 2 * N) - 2 * |ρ| * (1 - |ρ|) * V ≤ J) (hN : N ≤ 2 * D)
    (hS : p ^ 2 * exp (G / (2 * (1 - ρ ^ 2))) ≤ S) :
    p ^ 2 * exp (ρ / (1 + ρ) * b₀ ^ 2 + -ρ / (1 + ρ) * (1 + θ - -4 * ρ / (1 - ρ)) * L * (q / p) -
      -ρ / (1 - ρ) * M ^ 2 - -ρ / (1 + ρ) * (-4 * ρ / (1 - ρ) * K + 2)) ≤ S := by
  have h1ρ : 0 < 1 + ρ := by linarith [hρ.1]
  have h1ρ' : 0 < 1 - ρ := by linarith [hρ.2]
  obtain ⟨α, hα⟩ : ∃ α, α = -4 * ρ / (1 - ρ) := ⟨_, rfl⟩
  rw [← hα] at hsq ⊢
  have hpp : p⁻¹ * p = 1 := inv_mul_cancel₀ hp.ne'
  have hc : 0 ≤ ρ ^ 2 - ρ := by nlinarith [hρ.2]
  have hα0 : 0 ≤ α := by rw [hα]; exact div_nonneg (by linarith [hρ.2]) h1ρ'.le
  have hα1 : α * (1 - ρ) = -4 * ρ := by rw [hα, div_mul_cancel₀ _ h1ρ'.ne']
  have hcα : (ρ ^ 2 - ρ) * α = 4 * ρ ^ 2 := by linear_combination (-ρ) * hα1
  have hX' : p⁻¹ * X ≤ b₀ ^ 2 - α * (p⁻¹ * Y) - (1 + θ - α) * L * (q / p) + 2 := by
    have h := mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hp.le)
    have e : p⁻¹ * (b₀ ^ 2 * p - α * Y - (1 + θ - α) * L * q + 2 * p) =
        b₀ ^ 2 - α * (p⁻¹ * Y) - (1 + θ - α) * L * (q / p) + 2 := by
      rw [div_eq_mul_inv]
      linear_combination (b₀ ^ 2 + 2) * hpp
    exact h.trans e.le
  have hY' : D - K ≤ p⁻¹ * Y := by
    have h := mul_le_mul_of_nonneg_left hhalf (inv_nonneg.2 hp.le)
    have e : p⁻¹ * (p * D - K * p) = D - K := by linear_combination (D - K) * hpp
    exact e.symm.le.trans h
  have s1 := mul_le_mul_of_nonneg_left hX' hc
  have s2 := mul_le_mul_of_nonneg_left hY' (mul_nonneg hc hα0)
  have s3 := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 4 * ρ ^ 2)
  have hρabs : |ρ| = -ρ := abs_of_neg hρ.2
  rw [hρabs] at hJ
  have s4 := mul_le_mul_of_nonneg_left hV
    (by nlinarith [hρ.1, hρ.2] : (0 : ℝ) ≤ 2 * -ρ * (1 - -ρ))
  have hcαD : (ρ ^ 2 - ρ) * α * D = 4 * ρ ^ 2 * D := by rw [hcα]
  have hcαK : (ρ ^ 2 - ρ) * α * K = 4 * ρ ^ 2 * K := by rw [hcα]
  have hL0 : -(2 * -ρ * (1 + ρ) * M ^ 2) -
      2 * (ρ ^ 2 - ρ) * (b₀ ^ 2 + α * K - (1 + θ - α) * L * (q / p) + 2) ≤ G := by
    linarith [hI, hJ, s1, s2, s3, s4, hcαD, hcαK]
  have hk : 0 < 2 * (1 - ρ ^ 2) := by nlinarith [hρ.1, hρ.2]
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sq_nonneg p)) hS
  rw [le_div_iff₀ hk]
  have e := mul_two_mul_one_sub_sq_eq h1ρ.ne' h1ρ'.ne' (b₀ ^ 2) (1 + θ - α) (α * K) (q / p)
    (M ^ 2) L
  linarith [e, hL0]

theorem sq_mul_exp_le_noiseStability_of_subset {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 0) (hu : ‖u‖ = 1)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) {b₀ θ L M : ℝ} (hb₀ : 1 ≤ b₀)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθρ : -4 * ρ / (1 - ρ) ≤ 1 + θ) (hL : 0 ≤ L)
    (hpb : gaussianTail b₀ = (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hsub : A ⊆ {y | θ * b₀ ≤ ⟪u, y⟫})
    (hM : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ⟪u, v⟫ = 0 →
      ∫ y in A, ⟪v, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
        M * (stdGaussian (EuclideanSpace ℝ (Fin n))).real A) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ^ 2 * exp (ρ / (1 + ρ) * b₀ ^ 2 +
      -ρ / (1 + ρ) * (1 + θ - -4 * ρ / (1 - ρ)) * L *
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).real (A ∩ {y | ⟪u, y⟫ < b₀ - L / b₀}) /
          (stdGaussian (EuclideanSpace ℝ (Fin n))).real A) -
      -ρ / (1 - ρ) * M ^ 2 -
      -ρ / (1 + ρ) * (-4 * ρ / (1 - ρ) * (log (2 / θ) + θ⁻¹) + 2)) ≤
      noiseStability ρ A := by
  have hp : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
    rw [← hpb]; exact gaussianTail_pos b₀
  obtain ⟨P, hPm, hP⟩ := exists_orthogonalProjection hu
  obtain ⟨T, R, x, hTm, hRm, hxdef, hx, hmap, hTP, hRint, hRcost⟩ :=
    exists_map_fiber hu hA hp hPm hP
  have hPlaw := map_orthogonalProjection hu hPm hP
  have hsq := setIntegral_inner_sq_le hρ.2 hu hA hb₀ hθρ hL hpb hsub
  have hhalf := mul_integral_mul_log_sub_le hu hA hb₀ hθ hθ1 hpb hsub hxdef hx
  have key := sq_mul_exp_le_noiseStability_of_map_eq hρ hA hp hTm hmap
  obtain ⟨S, hSdef⟩ : ∃ S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ∀ y, S y = (R (P y) : EuclideanSpace ℝ (Fin n)) - (P y : EuclideanSpace ℝ (Fin n)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hSfun : S = fun y ↦ (R (P y) : EuclideanSpace ℝ (Fin n)) -
      (P y : EuclideanSpace ℝ (Fin n)) := funext hSdef
  have hSm : Measurable S := by
    rw [hSfun]
    exact (measurable_subtype_coe.comp (hRm.comp hPm)).sub (measurable_subtype_coe.comp hPm)
  have hnS : ∀ y, ‖S y‖ ^ 2 = ‖R (P y) - P y‖ ^ 2 := fun y ↦ by
    rw [hSdef, ← Submodule.coe_sub]
    rfl
  have hRm2 : Measurable fun w : (ℝ ∙ u)ᗮ ↦ ‖R w - w‖ ^ 2 :=
    (hRm.sub measurable_id).norm.pow_const 2
  have hSint : Integrable (fun y ↦ ‖S y‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    have h := hRint
    rw [← hPlaw] at h
    exact (h.comp_measurable hPm).congr (ae_of_all _ fun y ↦ (hnS y).symm)
  have hSeq : ∫ y, ‖S y‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ w, ‖R w - w‖ ^ 2 ∂stdGaussian (ℝ ∙ u)ᗮ := by
    rw [← hPlaw, integral_map hPm.aemeasurable hRm2.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hnS)
  have hSu : ∀ y, ⟪u, S y⟫ = 0 := fun y ↦ by
    rw [hSdef, inner_sub_right, inner_coe_orthogonal, inner_coe_orthogonal, sub_zero]
  have hTdec : ∀ y, T y = (y + S y) + (⟪u, T y⟫ - ⟪u, y⟫) • u := fun y ↦ by
    have h1 := hTP y
    have h2 := hP y
    rw [hSdef, ← h1, h2, sub_smul]
    abel
  have hST : ∀ e y, ⟪u, e⟫ = 0 → ⟪e, S y⟫ = ⟪e, T y⟫ - ⟪e, y⟫ := by
    intro e y heu
    have h1 := hTP y
    have h2 := hP y
    have heu' : ⟪e, u⟫ = 0 := by rw [real_inner_comm]; exact heu
    rw [hSdef, ← h1, h2, inner_sub_right, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, heu']
    ring
  have hSint1 : Integrable S (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ((memLp_two_iff_integrable_sq_norm hSm.aestronglyMeasurable).2 hSint).integrable one_le_two
  have hVM := sq_norm_integral_le_of_setIntegral_inner_le hp hTm hmap hSint1 hSu hST hM
  have hI := integral_correlatedQuadraticForm_sub_ge_of_fiber hρ hu hp hTm hmap hSm hSint hSu
    hTdec
  have hJ2 := (integral_correlatedQuadraticForm_sub_add_ge hρ hSm hSint).2
  rw [sum_sq_integral_apply hSint1] at hJ2
  exact sq_mul_exp_le_of_quadratic_bounds hρ hp hsq hhalf hVM hI hJ2 (hSeq.trans_le hRcost) key

end B0124
