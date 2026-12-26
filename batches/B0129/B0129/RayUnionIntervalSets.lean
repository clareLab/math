module

public import B0129.Orthant
public import B0129.Sheppard
public import B0129.SignProduct

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace
open B0070

variable {n : ℕ}

theorem integral_sum_mul_ornsteinUhlenbeck_sum {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {g : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ i, LinearGrowth (g i)) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) :
    ∫ x, (∑ i, c i * g i x) * ornsteinUhlenbeck ρ (fun y ↦ ∑ j, c j * g j y) x ∂γ[n] =
      ∑ i, ∑ j, c i * c j * ∫ x, g i x * ornsteinUhlenbeck ρ (g j) x ∂γ[n] := by
  have hT : ∀ x, ornsteinUhlenbeck ρ (fun y ↦ ∑ j, c j * g j y) x =
      ∑ j, c j * ornsteinUhlenbeck ρ (g j) x := by
    intro x
    unfold ornsteinUhlenbeck
    rw [integral_finsetSum _ fun j _ ↦ (integrable_comp_affine (hg j) _ _ x).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  simp_rw [hT, Finset.sum_mul, Finset.mul_sum]
  have hint : ∀ i j, Integrable (fun x ↦ c i * g i x * (c j * ornsteinUhlenbeck ρ (g j) x))
      (γ[n]) := fun i j ↦ by
    have := ((hg i).integrable_mul (linearGrowth_ornsteinUhlenbeck (hg j) hρ)).const_mul
      (c i * c j)
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only
    ring
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  congr 1
  ext x
  ring

theorem integral_indicator_mul_ornsteinUhlenbeck_halfSpace_one {ρ : ℝ}
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (p q : ℝ) :
    ∫ x, (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) p).indicator 1 x *
        ornsteinUhlenbeck ρ ((halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) q).indicator 1)
          x ∂γ[1] = orthantProbability ρ p q := by
  set e := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  simp_rw [ornsteinUhlenbeck_indicator_halfSpace he q hρ]
  set ψ : ℝ → ℝ := (Ici p).indicator fun t ↦ normalCdf ((ρ * t - q) / √(1 - ρ ^ 2)) with hψ
  have hψm : StronglyMeasurable ψ :=
    (Measurable.indicator (continuous_normalCdf.comp (by fun_prop)).measurable
      measurableSet_Ici).stronglyMeasurable
  have e1 : ∀ x : EuclideanSpace ℝ (Fin 1), (halfSpace e p).indicator
      (1 : EuclideanSpace ℝ (Fin 1) → ℝ) x * normalCdf ((ρ * ⟪e, x⟫ - q) / √(1 - ρ ^ 2)) =
      ψ ⟪e, x⟫ := by
    intro x
    simp only [hψ, Set.indicator_apply, halfSpace, mem_ofPred_eq, mem_Ici, Pi.one_apply]
    split_ifs <;> simp
  rw [integral_congr_ae (ae_of_all _ e1), integral_comp_inner e hψm, he,
    integral_gaussianReal_eq]
  simp only [one_mul, hψ, smul_eq_mul]
  have e2 : (fun t ↦ phi t * (Ici p).indicator (fun t ↦ normalCdf ((ρ * t - q) /
      √(1 - ρ ^ 2))) t) = (Ici p).indicator fun t ↦ normalCdf ((ρ * t - q) /
        √(1 - ρ ^ 2)) * phi t := by
    ext t
    by_cases ht : t ∈ Ici p <;> simp [ht, mul_comm]
  rw [e2, integral_indicator measurableSet_Ici]
  rfl

theorem indicator_rayUnionInterval_ae_eq {t : ℝ} (ht : 0 < t) :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}.indicator
        (1 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[γ[1]]
      fun x ↦ ∑ i, ![1, -1, 1, -1] i * ![fun _ ↦ 1,
        (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (-t)).indicator 1,
        (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0).indicator 1,
        (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t).indicator 1] i x := by
  have hne : ∀ᵐ x ∂γ[1], ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), x⟫ ≠ -t := by
    have h := stdGaussian_inner_eq (E := EuclideanSpace ℝ (Fin 1))
      (u := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (by simp) (-t)
    rw [ae_iff]
    simpa using h
  filter_upwards [hne] with x hx
  rw [inner_single_one] at hx
  simp only [Fin.sum_univ_four, Matrix.cons_val, Set.indicator_apply, halfSpace, mem_ofPred_eq,
    inner_single_one, Pi.one_apply]
  by_cases h1 : x 0 ≤ -t
  · have h2 : x 0 < -t := lt_of_le_of_ne h1 hx
    have h3 : ¬ (-t ≤ x 0) := not_le.2 h2
    have h4 : ¬ ((0 : ℝ) ≤ x 0) := by linarith
    have h5 : ¬ (t ≤ x 0) := by linarith
    simp [h1, h3, h4, h5]
  · have h3 : -t ≤ x 0 := by linarith
    by_cases h4 : (0 : ℝ) ≤ x 0
    · by_cases h5 : t ≤ x 0
      · have : ¬ x 0 < t := not_lt.2 h5
        simp [h1, h3, h4, h5, this]
      · have : x 0 < t := not_le.1 h5
        simp [h1, h3, h4, h5, this]
    · have : x 0 < t := by linarith
      simp [h1, h3, h4, this]

theorem linearGrowth_rayUnionInterval_terms (t : ℝ) :
    ∀ i, LinearGrowth (![fun _ ↦ 1,
      (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (-t)).indicator 1,
      (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0).indicator 1,
      (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t).indicator 1] i) := by
  intro i
  fin_cases i
  · exact linearGrowth_const 1
  · exact linearGrowth_indicator (measurableSet_halfSpace _ _)
  · exact linearGrowth_indicator (measurableSet_halfSpace _ _)
  · exact linearGrowth_indicator (measurableSet_halfSpace _ _)

theorem integral_one_stdGaussian_one : ∫ _x : EuclideanSpace ℝ (Fin 1), (1 : ℝ) ∂γ[1] = 1 := by
  simp

theorem integral_ornsteinUhlenbeck_halfSpace_one {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (c : ℝ) :
    ∫ x, ornsteinUhlenbeck ρ
        ((halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) c).indicator 1) x ∂γ[1] =
      1 - normalCdf c := by
  rw [integral_ornsteinUhlenbeck (linearGrowth_indicator (measurableSet_halfSpace _ _))
    ⟨hρ.1.le, hρ.2.le⟩, integral_indicator_one (measurableSet_halfSpace _ _),
    stdGaussian_real_halfSpace (by simp)]

theorem integral_indicator_halfSpace_single_one (c : ℝ) :
    ∫ x, (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) c).indicator
      (1 : EuclideanSpace ℝ (Fin 1) → ℝ) x ∂γ[1] = 1 - normalCdf c := by
  rw [integral_indicator_one (measurableSet_halfSpace _ _), stdGaussian_real_halfSpace (by simp)]

theorem noiseStability_rayUnionInterval_eq {t ρ : ℝ} (ht : 0 < t) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)} =
      1 - 2 * (1 - normalCdf (-t)) + 2 * (1 - normalCdf 0) - 2 * (1 - normalCdf t) +
        (orthantProbability ρ (-t) (-t) - orthantProbability ρ (-t) 0 +
          orthantProbability ρ (-t) t - orthantProbability ρ 0 (-t) + orthantProbability ρ 0 0 -
          orthantProbability ρ 0 t + orthantProbability ρ t (-t) - orthantProbability ρ t 0 +
          orthantProbability ρ t t) := by
  have hae := indicator_rayUnionInterval_ae_eq ht
  unfold noiseStability
  have h2 : (fun x ↦ {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}.indicator
      (1 : EuclideanSpace ℝ (Fin 1) → ℝ) x * ornsteinUhlenbeck ρ
        ({x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}.indicator 1) x) =ᵐ[γ[1]]
      fun x ↦ (∑ i, ![1, -1, 1, -1] i * ![fun _ ↦ 1,
        (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (-t)).indicator 1,
        (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0).indicator 1,
        (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t).indicator 1] i x) *
        ornsteinUhlenbeck ρ (fun y ↦ ∑ i, ![1, -1, 1, -1] i * ![fun _ ↦ 1,
        (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (-t)).indicator 1,
        (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0).indicator 1,
        (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t).indicator 1] i y) x := by
    filter_upwards [hae] with x hx
    rw [hx, ornsteinUhlenbeck_congr_ae hρ hae x]
  rw [integral_congr_ae h2,
    integral_sum_mul_ornsteinUhlenbeck_sum _ (linearGrowth_rayUnionInterval_terms t)
      (abs_le.2 ⟨hρ.1.le, hρ.2.le⟩)]
  simp only [Fin.sum_univ_four, Matrix.cons_val, ornsteinUhlenbeck_const, one_mul, mul_one,
    integral_one_stdGaussian_one,
    integral_ornsteinUhlenbeck_halfSpace_one hρ, integral_indicator_halfSpace_single_one,
    integral_indicator_mul_ornsteinUhlenbeck_halfSpace_one hρ]
  ring

theorem bivariateNormalPDF_neg (ρ p q : ℝ) :
    bivariateNormalPDF ρ (-p) (-q) = bivariateNormalPDF ρ p q := by
  unfold bivariateNormalPDF
  ring_nf

theorem bivariateNormalPDF_comm (ρ p q : ℝ) :
    bivariateNormalPDF ρ p q = bivariateNormalPDF ρ q p := by
  unfold bivariateNormalPDF
  ring_nf

theorem hasDerivAt_rayUnionInterval_expr (t : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun σ ↦ orthantProbability σ 0 0 -
      (1 - 2 * (1 - normalCdf (-t)) + 2 * (1 - normalCdf 0) - 2 * (1 - normalCdf t) +
        (orthantProbability σ (-t) (-t) - orthantProbability σ (-t) 0 +
          orthantProbability σ (-t) t - orthantProbability σ 0 (-t) + orthantProbability σ 0 0 -
          orthantProbability σ 0 t + orthantProbability σ t (-t) - orthantProbability σ t 0 +
          orthantProbability σ t t)))
      (-(2 * bivariateNormalPDF ρ t t - 4 * bivariateNormalPDF ρ t 0 +
        2 * bivariateNormalPDF ρ t (-t))) ρ := by
  have hV := fun p q ↦ hasDerivAt_orthantProbability hρ p q
  have h := (hV 0 0).sub (((((((((((hV (-t) (-t)).sub (hV (-t) 0)).add (hV (-t) t)).sub
    (hV 0 (-t))).add (hV 0 0)).sub (hV 0 t)).add (hV t (-t))).sub (hV t 0)).add
    (hV t t)).const_add (1 - 2 * (1 - normalCdf (-t)) + 2 * (1 - normalCdf 0) -
      2 * (1 - normalCdf t))))
  refine h.congr_deriv ?_
  have e1 : bivariateNormalPDF ρ (-t) (-t) = bivariateNormalPDF ρ t t := by
    unfold bivariateNormalPDF; ring_nf
  have e2 : bivariateNormalPDF ρ (-t) 0 = bivariateNormalPDF ρ t 0 := by
    unfold bivariateNormalPDF; ring_nf
  have e3 : bivariateNormalPDF ρ 0 (-t) = bivariateNormalPDF ρ t 0 := by
    unfold bivariateNormalPDF; ring_nf
  have e4 : bivariateNormalPDF ρ (-t) t = bivariateNormalPDF ρ t (-t) := by
    unfold bivariateNormalPDF; ring_nf
  have e5 : bivariateNormalPDF ρ 0 t = bivariateNormalPDF ρ t 0 := by
    unfold bivariateNormalPDF; ring_nf
  rw [e1, e2, e3, e4, e5]
  ring

theorem tendsto_rayUnionInterval_expr {t : ℝ} (ht : 0 < t) :
    Tendsto (fun σ ↦ orthantProbability σ 0 0 -
      (1 - 2 * (1 - normalCdf (-t)) + 2 * (1 - normalCdf 0) - 2 * (1 - normalCdf t) +
        (orthantProbability σ (-t) (-t) - orthantProbability σ (-t) 0 +
          orthantProbability σ (-t) t - orthantProbability σ 0 (-t) + orthantProbability σ 0 0 -
          orthantProbability σ 0 t + orthantProbability σ t (-t) - orthantProbability σ t 0 +
          orthantProbability σ t t))) (𝓝[<] 1) (𝓝 0) := by
  have hT := fun p q ↦ tendsto_orthantProbability p q
  have h := (hT 0 0).sub (((((((((((hT (-t) (-t)).sub (hT (-t) 0)).add (hT (-t) t)).sub
    (hT 0 (-t))).add (hT 0 0)).sub (hT 0 t)).add (hT t (-t))).sub (hT t 0)).add
    (hT t t)).const_add (1 - 2 * (1 - normalCdf (-t)) + 2 * (1 - normalCdf 0) -
      2 * (1 - normalCdf t))))
  convert h using 2
  rw [max_self, max_self, max_self, max_eq_right (by linarith : -t ≤ 0),
    max_eq_right (by linarith : -t ≤ t), max_eq_left (by linarith : -t ≤ 0),
    max_eq_right ht.le, max_eq_left (by linarith : -t ≤ t), max_eq_left ht.le,
    normalCdf_neg, normalCdf_zero]
  ring

theorem measurableSet_rayUnionInterval (t : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)} := by
  have hc : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    (continuous_euclidean_apply 0).measurable
  exact (measurableSet_le hc measurable_const).union
    ((measurableSet_le measurable_const hc).inter (measurableSet_lt hc measurable_const))

theorem stdGaussian_real_rayUnionInterval {t : ℝ} (ht : 0 < t) :
    (γ[1]).real {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)} = 1 / 2 := by
  rw [← integral_indicator_one (measurableSet_rayUnionInterval t),
    integral_congr_ae (indicator_rayUnionInterval_ae_eq ht),
    integral_finsetSum _ fun i _ ↦
      ((linearGrowth_rayUnionInterval_terms t i).integrable.const_mul _)]
  simp_rw [integral_const_mul]
  simp only [Fin.sum_univ_four, Matrix.cons_val, integral_one_stdGaussian_one,
    integral_indicator_halfSpace_single_one]
  rw [normalCdf_neg, normalCdf_zero]
  ring

theorem integrableOn_inv_sqrt_one_sub_sq {ρ : ℝ} (hρ : -1 < ρ) :
    IntegrableOn (fun σ : ℝ ↦ 1 / √(1 - σ ^ 2)) (Ioc ρ 1) :=
  intervalIntegral.integrableOn_deriv_of_nonneg continuous_arcsin.continuousOn
    (fun σ hσ ↦ hasDerivAt_arcsin (show -1 < σ by linarith [hσ.1]).ne' hσ.2.ne)
    (fun σ _ ↦ by positivity)

theorem integrableOn_rayUnionInterval_density (t : ℝ) {ρ : ℝ} (hρ : -1 < ρ) :
    IntegrableOn (fun σ ↦ 2 * bivariateNormalPDF σ t t - 4 * bivariateNormalPDF σ t 0 +
      2 * bivariateNormalPDF σ t (-t)) (Ioc ρ 1) := by
  refine ((integrableOn_inv_sqrt_one_sub_sq hρ).const_mul (4 / π)).mono' ?_
    (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ ?_)
  · refine Measurable.aestronglyMeasurable ?_
    unfold bivariateNormalPDF
    fun_prop
  · rcases eq_or_lt_of_le hσ.2 with h | h
    · subst h
      simp [bivariateNormalPDF]
    · have hσI : σ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hσ.1], h⟩
      have hs := Real.sqrt_pos.2 (one_sub_sq_pos_of_mem hσI)
      have a1 := bivariateNormalPDF_pos hσI t t
      have a2 := bivariateNormalPDF_pos hσI t 0
      have a3 := bivariateNormalPDF_pos hσI t (-t)
      have b1 := bivariateNormalPDF_le hσI t t
      have b2 := bivariateNormalPDF_le hσI t 0
      have b3 := bivariateNormalPDF_le hσI t (-t)
      have e : 4 / π * (1 / √(1 - σ ^ 2)) = 8 * (1 / (2 * π * √(1 - σ ^ 2))) := by
        field_simp
        ring
      rw [Real.norm_eq_abs, e, abs_le]
      constructor <;> linarith

theorem noiseStability_halfSpace_single_zero {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1) :
    noiseStability σ (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) =
      orthantProbability σ 0 0 :=
  integral_indicator_mul_ornsteinUhlenbeck_halfSpace_one hσ 0 0

theorem rayUnionInterval_deficit_eq_integral {t ρ : ℝ} (ht : 0 < t) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    noiseStability ρ (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)} =
      ∫ σ in Ioo ρ 1, (2 * bivariateNormalPDF σ t t - 4 * bivariateNormalPDF σ t 0 +
        2 * bivariateNormalPDF σ t (-t)) := by
  set H := halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  set A := {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}
  set D : ℝ → ℝ := fun σ ↦ noiseStability σ H - noiseStability σ A with hD
  have hDeq : ∀ σ ∈ Ioo (-1 : ℝ) 1, D σ = orthantProbability σ 0 0 -
      (1 - 2 * (1 - normalCdf (-t)) + 2 * (1 - normalCdf 0) - 2 * (1 - normalCdf t) +
        (orthantProbability σ (-t) (-t) - orthantProbability σ (-t) 0 +
          orthantProbability σ (-t) t - orthantProbability σ 0 (-t) + orthantProbability σ 0 0 -
          orthantProbability σ 0 t + orthantProbability σ t (-t) - orthantProbability σ t 0 +
          orthantProbability σ t t)) := fun σ hσ ↦ by
    simp only [hD]
    rw [noiseStability_halfSpace_single_zero hσ, noiseStability_rayUnionInterval_eq ht hσ]
  have hD1 : D 1 = 0 := by
    simp only [hD]
    rw [noiseStability_one (measurableSet_halfSpace _ _), noiseStability_one
      (measurableSet_rayUnionInterval t), stdGaussian_real_rayUnionInterval ht,
      stdGaussian_real_halfSpace (by simp), normalCdf_zero]
    ring
  have hderiv : ∀ σ ∈ Ioo (-1 : ℝ) 1, HasDerivAt D (-(2 * bivariateNormalPDF σ t t -
      4 * bivariateNormalPDF σ t 0 + 2 * bivariateNormalPDF σ t (-t))) σ := by
    intro σ hσ
    refine (hasDerivAt_rayUnionInterval_expr t hσ).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with τ hτ using hDeq τ hτ
  have hlim : Tendsto D (𝓝[<] 1) (𝓝 0) := by
    refine (tendsto_rayUnionInterval_expr ht).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with τ hτ using
      (hDeq τ hτ).symm
  have hcont : ContinuousOn D (Icc ρ 1) := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.2 with h | h
    · subst h
      have h1 : ContinuousWithinAt D (Iio 1) 1 := by
        rw [ContinuousWithinAt, hD1]
        exact hlim
      exact (continuousWithinAt_Iio_iff_Iic.1 h1).mono Icc_subset_Iic_self
    · exact (hderiv σ ⟨by linarith [hσ.1], h⟩).continuousAt.continuousWithinAt
  have hint := integrableOn_rayUnionInterval_density t hρ1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hρ2.le hcont
    (fun σ hσ ↦ (hderiv σ ⟨by linarith [hσ.1], hσ.2⟩).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ2.le).2 hint.neg)
  rw [intervalIntegral.integral_neg, hD1, intervalIntegral.integral_of_le hρ2.le,
    integral_Ioc_eq_integral_Ioo] at hftc
  have : D ρ = ∫ σ in Ioo ρ 1, (2 * bivariateNormalPDF σ t t - 4 * bivariateNormalPDF σ t 0 +
      2 * bivariateNormalPDF σ t (-t)) := by linarith
  exact this

end B0129
