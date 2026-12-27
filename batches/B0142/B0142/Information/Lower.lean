module

public import B0142.Expansion.Convergence
public import B0142.Expansion.Covariance
public import B0142.Gaussian.Moments
public import B0142.Information.AtomicMixture
public import B0142.Model.Product
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {n D : ℕ} {m : Fin n → ℝ}

theorem exists_label_law (hm : ∀ i, 0 < m i) (hm1 : ∑ i, m i = 1) (D : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : Ω → Fin n) (G : Ω → EuclideanSpace ℝ (Fin D)), Measurable B ∧ Measurable G ∧
      (∀ i, P (B ⁻¹' {i}) = ENNReal.ofReal (m i)) ∧
      P.map G = stdGaussian (EuclideanSpace ℝ (Fin D)) ∧ IndepFun G B P := by
  have hsum : ∑ i, ENNReal.ofReal (m i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hm i).le, hm1, ENNReal.ofReal_one]
  obtain ⟨Ω, _, P, _, B, G, hB, hG, hBs, hGlaw, hind⟩ :=
    exists_label_gaussian (PMF.ofFintype (fun i ↦ ENNReal.ofReal (m i)) hsum).toMeasure D
  refine ⟨Ω, inferInstance, P, inferInstance, B, G, hB, hG, fun i ↦ ?_, hGlaw, hind⟩
  rw [hBs _ (measurableSet_singleton i), PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton i), PMF.ofFintype_apply]

theorem exists_atomicMixture_model (hm : ∀ i, 0 < m i) (hm1 : ∑ i, m i = 1)
    {v : Fin n → EuclideanSpace ℝ (Fin D)} (hv : ∀ i, ‖v i‖ ≤ 2) (hv0 : ∑ i, m i • v i = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : Ω → EuclideanSpace ℝ (Fin D)), Measurable W ∧ (∀ ω, ‖W ω‖ ≤ 2) ∧
      ∫ ω, W ω ∂P = 0 ∧
      (∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin D)), marginalDensity P (fun ω ↦ t • W ω) y =
        ∑ i, m i * likelihoodRatio (t • v i) y) ∧
      ∫ ω, ∫ ω', ⟪W ω, W ω'⟫ ^ 2 ∂P ∂P = ∑ i, ∑ j, m i * m j * ⟪v i, v j⟫ ^ 2 := by
  obtain ⟨Ω, _, P, _, B, G, hB, -, hBs, -, -⟩ := exists_label_law hm hm1 D
  have hBm : ∀ i, P.real (B ⁻¹' {i}) = m i := fun i ↦ by
    rw [measureReal_def, hBs i, ENNReal.toReal_ofReal (hm i).le]
  refine ⟨Ω, inferInstance, P, inferInstance, fun ω ↦ v (B ω), Measurable.of_discrete.comp hB,
    fun ω ↦ hv _, ?_, fun t y ↦ marginalDensity_comp_label hB hBm (fun i ↦ t • v i) y, ?_⟩
  · rw [integral_comp_label hB v]
    simp_rw [hBm]
    exact hv0
  · have hin : ∀ ω, ∫ ω', ⟪v (B ω), v (B ω')⟫ ^ 2 ∂P = ∑ j, m j * ⟪v (B ω), v j⟫ ^ 2 :=
      fun ω ↦ by
        rw [integral_comp_label hB (fun j ↦ ⟪v (B ω), v j⟫ ^ 2)]
        simp_rw [hBm, smul_eq_mul]
    simp_rw [hin]
    rw [integral_comp_label hB (fun i ↦ ∑ j, m j * ⟪v i, v j⟫ ^ 2)]
    simp_rw [hBm, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem tendsto_divergence_atomicMixture (hm : ∀ i, 0 < m i) (hm1 : ∑ i, m i = 1)
    {v : Fin n → EuclideanSpace ℝ (Fin D)} (hv : ∀ i, ‖v i‖ ≤ 2) (hv0 : ∑ i, m i • v i = 0)
    {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψ0 : ∀ s, 1 / 2 ≤ s → 0 ≤ ψ s ∧ ψ s ≤ 2 * (s - 1) ^ 2)
    (hψ : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3) :
    Tendsto (fun t : ℝ ↦ (∫ y, ψ (∑ i, m i * likelihoodRatio (t • v i) y)
        ∂stdGaussian (EuclideanSpace ℝ (Fin D))) / t ^ 4) (𝓝[>] 0)
      (𝓝 ((∑ i, ∑ j, m i * m j * ⟪v i, v j⟫ ^ 2) / 4)) := by
  obtain ⟨Ω, _, P, _, W, hW, hb, h0, hmarg, hdouble⟩ := exists_atomicMixture_model hm hm1 hv hv0
  have h := tendsto_integral_div_pow_four (P := P) hψm hψ0 hψ hW hb h0
  rw [integral_quadratic_sq_eq hW hb, hdouble] at h
  refine h.congr fun t ↦ ?_
  simp_rw [hmarg]

theorem tendsto_atomicMixture_density (hm : ∀ i, 0 < m i) (hm1 : ∑ i, m i = 1)
    {v : Fin n → EuclideanSpace ℝ (Fin D)} (hv : ∀ i, ‖v i‖ ≤ 2) (hv0 : ∑ i, m i • v i = 0)
    (y : EuclideanSpace ℝ (Fin D)) :
    Tendsto (fun t : ℝ ↦ ∑ i, m i * likelihoodRatio (t • v i) y) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ (∑ i, m i * likelihoodRatio (t • v i) y - 1) / t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Ω, _, P, _, W, hW, hb, h0, hmarg, -⟩ := exists_atomicMixture_model hm hm1 hv hv0
  have h1 := tendsto_marginalDensity_smul (P := P) hW hb h0 y
  have h2 := tendsto_marginalDensity_sub_div (P := P) hW hb h0 y
  simp_rw [hmarg] at h1 h2
  refine ⟨h1, ?_⟩
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h3 := ht.mul h2
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (htt : 0 < t)
  field_simp

theorem tendsto_likelihoodRatio_sub_div (v y : EuclideanSpace ℝ (Fin D)) :
    Tendsto (fun t : ℝ ↦ (likelihoodRatio (t • v) y - 1) / t) (𝓝[>] 0) (𝓝 ⟪v, y⟫) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * ⟪v, y⟫) ⟪v, y⟫ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const ⟪v, y⟫
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ‖v‖ ^ 2 / 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)).div_const 2
  have hg : HasDerivAt (fun t : ℝ ↦ t * ⟪v, y⟫ - t ^ 2 * ‖v‖ ^ 2 / 2) ⟪v, y⟫ 0 := by
    have h := h1.sub h2
    rw [sub_zero] at h
    exact h
  have hf := hg.exp
  have hs := hf.tendsto_slope_zero_right
  simp only [zero_add, sub_zero, zero_pow two_ne_zero, zero_mul, zero_div, exp_zero,
    one_mul, smul_eq_mul] at hs
  refine hs.congr fun t ↦ ?_
  rw [likelihoodRatio_smul, inv_mul_eq_div]

end B0142
