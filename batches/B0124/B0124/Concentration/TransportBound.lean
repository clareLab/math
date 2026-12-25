module

public import B0124.Transport.Knothe
public import B0124.Transport.Comparison

@[expose] public section

namespace B0124

open B0070 (ornsteinUhlenbeck noiseStability halfSpace)

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem noiseStability_univ (ρ : ℝ) :
    noiseStability ρ (univ : Set (EuclideanSpace ℝ (Fin n))) = 1 := by
  unfold noiseStability
  simp only [indicator_univ, Pi.one_apply, one_mul]
  have h : ∀ x, ornsteinUhlenbeck ρ (1 : EuclideanSpace ℝ (Fin n) → ℝ) x = 1 := fun x ↦
    B0070.ornsteinUhlenbeck_const ρ 1 x
  simp only [h, integral_const, probReal_univ, smul_eq_mul, mul_one]

theorem integral_comp_of_map_eq {A : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT : Measurable T) {c : ℝ}
    (hc : 0 ≤ c) (hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map T =
      ENNReal.ofReal c • (stdGaussian (EuclideanSpace ℝ (Fin n))).restrict A)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin n) → F}
    (hg : AEStronglyMeasurable g ((stdGaussian (EuclideanSpace ℝ (Fin n))).map T)) :
    ∫ z, g (T z) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      c • ∫ y in A, g y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [← integral_map hT.aemeasurable hg, hmap, integral_smul_measure, ENNReal.toReal_ofReal hc]

theorem integrable_comp_of_map_eq {A : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT : Measurable T) {c : ℝ}
    (hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map T =
      ENNReal.ofReal c • (stdGaussian (EuclideanSpace ℝ (Fin n))).restrict A)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hgm : Measurable g)
    (hg : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun z ↦ g (T z)) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h : Integrable g ((stdGaussian (EuclideanSpace ℝ (Fin n))).map T) := by
    rw [hmap]
    exact hg.restrict.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure hgm.aestronglyMeasurable hT.aemeasurable).1 h

theorem integrable_norm_sub_sq_of_map_eq {A : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT : Measurable T) {c : ℝ}
    (hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map T =
      ENNReal.ofReal c • (stdGaussian (EuclideanSpace ℝ (Fin n))).restrict A) :
    Integrable (fun z ↦ ‖T z - z‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h1 := integrable_comp_of_map_eq hT hmap (g := fun y ↦ ‖y‖ ^ 2) (by fun_prop)
    (integrable_norm_sq_stdGaussian (n := n))
  have h2 := integrable_norm_sq_stdGaussian (n := n)
  refine ((h1.add h2).const_mul 2).mono'
    ((hT.sub measurable_id).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h3 := norm_sub_le (T z) z
  have h4 := norm_nonneg (T z - z)
  have h5 := norm_nonneg (T z)
  have h6 := norm_nonneg z
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖T z‖ - ‖z‖)]

theorem sq_mul_exp_le_noiseStability_of_map_eq {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 0)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hp : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT : Measurable T)
    (hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map T =
      ENNReal.ofReal ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A)⁻¹ •
        (stdGaussian (EuclideanSpace ℝ (Fin n))).restrict A) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ^ 2 *
      exp ((∫ p, (correlatedQuadraticForm ρ p.1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2) -
        correlatedQuadraticForm ρ (T p.1) (T (ρ • p.1 + √(1 - ρ ^ 2) • p.2)))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n)))) / (2 * (1 - ρ ^ 2))) ≤
      noiseStability ρ A := by
  set p := (stdGaussian (EuclideanSpace ℝ (Fin n))).real A
  have hρ' : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨hρ.1, hρ.2.trans zero_lt_one⟩
  have hS := integrable_norm_sub_sq_of_map_eq hT hmap
  have hI := (integral_correlatedQuadraticForm_sub_ge hρ hT hS).1
  have key := noiseStability_mul_exp_le hρ' hA MeasurableSet.univ hT
    (κ := ENNReal.ofReal p⁻¹) ENNReal.ofReal_ne_top (by rw [Measure.restrict_univ]; exact hmap)
    (by simpa only [univ_prod_univ, indicator_univ] using hI)
    (by rw [noiseStability_univ]; exact one_pos)
  simp only [univ_prod_univ, indicator_univ, noiseStability_univ, one_mul, div_one,
    ENNReal.toReal_ofReal (inv_nonneg.2 hp.le)] at key
  have h := mul_le_mul_of_nonneg_left key (sq_nonneg p)
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, one_mul] at h

theorem sum_sq_integral_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → EuclideanSpace ℝ (Fin n)} (hF : Integrable F μ) :
    ∑ i, (∫ a, F a i ∂μ) ^ 2 = ‖∫ a, F a ∂μ‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : ∀ v : EuclideanSpace ℝ (Fin n), ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i :=
    fun v ↦ by simp [EuclideanSpace.inner_single_left]
  have h2 := integral_inner (𝕜 := ℝ) hF (EuclideanSpace.single i (1 : ℝ))
  simp only [h] at h2
  rw [h2]

theorem sq_mul_exp_le_noiseStability {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 0)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hp : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ^ 2 *
      exp (-(8 * ρ ^ 2 * -log ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A) +
        2 * |ρ| * (1 - |ρ|) * ‖((stdGaussian (EuclideanSpace ℝ (Fin n))).real A)⁻¹ •
          ∫ y in A, y ∂stdGaussian (EuclideanSpace ℝ (Fin n))‖ ^ 2) / (2 * (1 - ρ ^ 2))) ≤
      noiseStability ρ A := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set p := γ.real A
  set x : EuclideanSpace ℝ (Fin n) → ℝ := A.indicator fun _ ↦ p⁻¹ with hxdef
  have hx : IsBoundedProbabilityDensity γ x := by
    refine ⟨measurable_const.indicator hA, fun z ↦ indicator_nonneg (fun _ _ ↦ by positivity) z,
      ⟨p⁻¹, fun z ↦ ?_⟩, ?_⟩
    · by_cases hz : z ∈ A
      · rw [hxdef, indicator_of_mem hz]
      · rw [hxdef, indicator_of_notMem hz]
        positivity
    · rw [hxdef, integral_indicator hA, setIntegral_const, smul_eq_mul]
      exact mul_inv_cancel₀ hp.ne'
  obtain ⟨R, hRm, hRmap, hRint, hRcost⟩ := exists_map_sq_le_two_mul_entropy hx
  have hwd : γ.withDensity (fun z ↦ ENNReal.ofReal (x z)) = ENNReal.ofReal p⁻¹ • γ.restrict A := by
    have e : (fun z ↦ ENNReal.ofReal (x z)) = A.indicator fun _ ↦ ENNReal.ofReal p⁻¹ := by
      funext z
      by_cases hz : z ∈ A
      · rw [hxdef, indicator_of_mem hz, indicator_of_mem hz]
      · rw [hxdef, indicator_of_notMem hz, indicator_of_notMem hz, ENNReal.ofReal_zero]
    rw [e, withDensity_indicator hA, withDensity_const]
  rw [hwd] at hRmap
  have hent : ∫ z, x z * log (x z) ∂γ = -log p := by
    have e : (fun z ↦ x z * log (x z)) = A.indicator fun _ ↦ p⁻¹ * log p⁻¹ := by
      funext z
      by_cases hz : z ∈ A
      · rw [hxdef, indicator_of_mem hz, indicator_of_mem hz]
      · rw [hxdef, indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    rw [e, integral_indicator hA, setIntegral_const, smul_eq_mul, log_inv, ← mul_assoc,
      mul_inv_cancel₀ hp.ne', one_mul]
  have hb := integral_correlatedQuadraticForm_sub_ge hρ hRm hRint
  have hmain := sq_mul_exp_le_noiseStability_of_map_eq hρ hA hp hRm hRmap
  refine le_trans ?_ hmain
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sq_nonneg p)
  have hk : 0 < 2 * (1 - ρ ^ 2) := by nlinarith [hρ.1, hρ.2]
  refine div_le_div_of_nonneg_right ?_ hk.le
  have hR1 : Integrable R γ := by
    have h := (integrable_map_measure (μ := γ) (f := R) (g := id)
      aestronglyMeasurable_id hRm.aemeasurable).1
    refine h ?_
    rw [hRmap]
    exact IsGaussian.integrable_id.restrict.smul_measure ENNReal.ofReal_ne_top
  have hRint1 : Integrable (fun z ↦ R z - z) γ := hR1.sub IsGaussian.integrable_id
  have hmean : ∫ z, (R z - z) ∂γ = p⁻¹ • ∫ y in A, y ∂γ := by
    have hid : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z) γ := IsGaussian.integrable_id
    have hid0 : ∫ z, z ∂γ = 0 := integral_id_stdGaussian
    rw [integral_sub hR1 hid, hid0, sub_zero]
    exact integral_comp_of_map_eq (g := id) hRm (inv_nonneg.2 hp.le) hRmap
      aestronglyMeasurable_id
  rw [sum_sq_integral_apply hRint1, hmean] at hb
  have h8 : 4 * ρ ^ 2 * ∫ z, ‖R z - z‖ ^ 2 ∂γ ≤ 8 * ρ ^ 2 * -log p := by
    rw [hent] at hRcost
    nlinarith [sq_nonneg ρ]
  linarith [hb.2]

end B0124
