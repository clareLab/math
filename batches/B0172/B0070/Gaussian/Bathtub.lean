module

public import B0070.Gaussian.Projection
public import B0070.Normal.Quantile

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integral_posPart_inner_stdGaussian {e : E} (he : ‖e‖ = 1) (c : ℝ) :
    ∫ w, max (⟪e, w⟫ - c) 0 ∂stdGaussian E = phi c - c * (1 - normalCdf c) := by
  have h := integral_comp_inner e (ψ := fun t ↦ max (t - c) 0) (by fun_prop)
  rw [h, he, integral_gaussianReal_eq]
  simp only [one_mul, smul_eq_mul]
  rw [← integral_posPart_mul_phi]
  congr 1
  ext t
  ring

theorem setIntegral_inner_le_phi_normalQuantile {B : Set E} (hB : MeasurableSet B)
    (hq : (stdGaussian E).real B ∈ Ioo 0 1) {e : E} (he : ‖e‖ = 1) :
    ∫ w in B, ⟪e, w⟫ ∂stdGaussian E ≤ phi (normalQuantile ((stdGaussian E).real B)) := by
  set q := (stdGaussian E).real B
  set c := normalQuantile (1 - q)
  have hq' : 1 - q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hc : 1 - normalCdf c = q := by rw [normalCdf_normalQuantile hq']; ring
  have hint1 : Integrable (fun w ↦ B.indicator (fun w ↦ ⟪e, w⟫ - c) w) (stdGaussian E) :=
    ((integrable_inner_stdGaussian e).sub (integrable_const c)).indicator hB
  have hint2 : Integrable (fun w ↦ max (⟪e, w⟫ - c) 0) (stdGaussian E) :=
    ((integrable_inner_stdGaussian e).sub (integrable_const c)).pos_part
  have hle : ∫ w, B.indicator (fun w ↦ ⟪e, w⟫ - c) w ∂stdGaussian E ≤
      ∫ w, max (⟪e, w⟫ - c) 0 ∂stdGaussian E := by
    refine integral_mono hint1 hint2 fun w ↦ ?_
    by_cases hw : w ∈ B
    · simp only [indicator_of_mem hw]
      exact le_max_left _ _
    · simp only [indicator_of_notMem hw]
      exact le_max_right _ _
  rw [integral_indicator hB, integral_sub (integrable_inner_stdGaussian e).integrableOn
    (integrable_const c).integrableOn, setIntegral_const, smul_eq_mul,
    integral_posPart_inner_stdGaussian he, hc] at hle
  have : phi c = phi (normalQuantile q) := phi_normalQuantile_one_sub hq
  linarith

theorem norm_setIntegral_id_le {B : Set E} (hB : MeasurableSet B)
    (hq : (stdGaussian E).real B ∈ Ioo 0 1) :
    ‖∫ w in B, w ∂stdGaussian E‖ ≤ phi (normalQuantile ((stdGaussian E).real B)) := by
  set v := ∫ w in B, w ∂stdGaussian E
  rcases eq_or_ne v 0 with h | h
  · rw [h, norm_zero]
    exact phi_nonneg _
  set e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have h1 := setIntegral_inner_le_phi_normalQuantile hB hq he
  have h2 : ∫ w in B, ⟪e, w⟫ ∂stdGaussian E = ‖v‖ := by
    rw [integral_inner (𝕜 := ℝ) (f := fun w ↦ w) IsGaussian.integrable_id.integrableOn]
    simp only [e, real_inner_smul_left]
    change ‖v‖⁻¹ * ⟪v, v⟫ = ‖v‖
    rw [real_inner_self_eq_norm_sq]
    field_simp
  linarith

end B0070
