module

public import B0070.Interpolation.Monotonicity
public import B0124.Normal.Orthant

@[expose] public section

namespace B0124

open B0070

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

noncomputable def semigroupInterpolationPair (ρ : ℝ) (A B : Set (EuclideanSpace ℝ (Fin n)))
    (s : ℝ) : ℝ :=
  ∫ y, upperOrthantProbability ((ρ - s ^ 2) / (1 - s ^ 2))
    (-normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y))
    (-normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y))
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))

noncomputable def interpolationPairDerivative (ρ : ℝ) (A B : Set (EuclideanSpace ℝ (Fin n)))
    (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  bivariateNormalPDF ((ρ - s ^ 2) / (1 - s ^ 2))
      (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y))
      (normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y)) *
        (-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2) +
    normalCdf ((normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y) -
      (ρ - s ^ 2) / (1 - s ^ 2) * normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) /
        √(1 - ((ρ - s ^ 2) / (1 - s ^ 2)) ^ 2)) * timeDerivativeOrnsteinUhlenbeck s A y +
    normalCdf ((normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y) -
      (ρ - s ^ 2) / (1 - s ^ 2) * normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y)) /
        √(1 - ((ρ - s ^ 2) / (1 - s ^ 2)) ^ 2)) * timeDerivativeOrnsteinUhlenbeck s B y

theorem continuous_bivariateNormalPDF_pair (a : ℝ) :
    Continuous fun z : ℝ × ℝ ↦ bivariateNormalPDF a z.1 z.2 := by
  unfold bivariateNormalPDF
  fun_prop

theorem measurable_upperOrthant_quantile {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (s : ℝ) :
    Measurable fun y ↦ upperOrthantProbability a
      (-normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y))
      (-normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y)) :=
  (continuous_upperOrthantProbability_pair ha).measurable.comp
    (((measurable_normalQuantile.comp (measurable_ornsteinUhlenbeck_indicator hA s)).neg).prodMk
      ((measurable_normalQuantile.comp (measurable_ornsteinUhlenbeck_indicator hB s)).neg))

theorem integrable_upperOrthant_quantile {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (s : ℝ) :
    Integrable (fun y ↦ upperOrthantProbability a
      (-normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y))
      (-normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  (integrable_const (1 : ℝ)).mono'
    (measurable_upperOrthant_quantile hA hB ha s).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (upperOrthantProbability_nonneg _ _ _)]
      exact upperOrthantProbability_le_one _ _ _)

theorem semigroupInterpolationPair_zero {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (ρ : ℝ) :
    semigroupInterpolationPair ρ A B 0 =
      upperOrthantProbability ρ (-normalQuantile ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A))
        (-normalQuantile ((stdGaussian (EuclideanSpace ℝ (Fin n))).real B)) := by
  unfold semigroupInterpolationPair
  simp_rw [ornsteinUhlenbeck_zero, integral_indicator_one hA, integral_indicator_one hB]
  simp

theorem semigroupInterpolationPair_sqrt {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hA1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A < 1)
    (hB0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real B)
    (hB1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real B < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    semigroupInterpolationPair ρ A B √ρ =
      ∫ x, A.indicator 1 x * ornsteinUhlenbeck ρ (B.indicator 1) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hs : √ρ ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, (sqrt_lt_one hρ).le⟩
  have hs' : √ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [Real.sqrt_nonneg ρ], sqrt_lt_one hρ⟩
  have hsI : √ρ ∈ Icc (-1 : ℝ) 1 := ⟨hs'.1.le, hs'.2.le⟩
  have hT := linearGrowth_ornsteinUhlenbeck (linearGrowth_indicator hB) (abs_le.2 hsI)
  have e : ornsteinUhlenbeck ρ (B.indicator 1) =
      ornsteinUhlenbeck √ρ (ornsteinUhlenbeck √ρ (B.indicator 1)) := by
    rw [ornsteinUhlenbeck_comp (linearGrowth_indicator hB) hs hs, Real.mul_self_sqrt hρ.1.le]
  rw [e, integral_mul_ornsteinUhlenbeck_comm (linearGrowth_indicator hA) hT hsI]
  unfold semigroupInterpolationPair
  rw [Real.sq_sqrt hρ.1.le, sub_self, zero_div]
  congr 1
  ext y
  rw [upperOrthantProbability_zero, normalCdf_neg, normalCdf_neg, sub_sub_cancel, sub_sub_cancel,
    normalCdf_normalQuantile (ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y),
    normalCdf_normalQuantile (ornsteinUhlenbeck_indicator_mem_Ioo hB hB0 hB1 hs' y), mul_comm]

theorem continuousOn_semigroupInterpolationPair {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hA1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A < 1)
    (hB0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real B)
    (hB1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real B < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (semigroupInterpolationPair ρ A B) (Icc 0 √ρ) := by
  refine continuousOn_of_dominated (bound := fun _ ↦ 1) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    (integrable_const 1) (ae_of_all _ fun y ↦ ?_)
  · exact (measurable_upperOrthant_quantile hA hB (sub_sq_div_one_sub_sq_mem_Ioo hρ hs)
      s).aestronglyMeasurable
  · refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (upperOrthantProbability_nonneg _ _ _)]
    exact upperOrthantProbability_le_one _ _ _
  · intro s hs
    have ha := sub_sq_div_one_sub_sq_mem_Ioo hρ hs
    have hs' := mem_Ioo_of_mem_Icc_sqrt hρ hs
    have huA := ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y
    have huB := ornsteinUhlenbeck_indicator_mem_Ioo hB hB0 hB1 hs' y
    have hcA : ContinuousAt (fun s : ℝ ↦ ornsteinUhlenbeck s (A.indicator 1) y) s :=
      (continuousAt_ornsteinUhlenbeck_indicator hA (p := (s, y)) hs').comp
        (f := fun s : ℝ ↦ (s, y)) (by fun_prop)
    have hcB : ContinuousAt (fun s : ℝ ↦ ornsteinUhlenbeck s (B.indicator 1) y) s :=
      (continuousAt_ornsteinUhlenbeck_indicator hB (p := (s, y)) hs').comp
        (f := fun s : ℝ ↦ (s, y)) (by fun_prop)
    have h1 : ContinuousAt (fun s : ℝ ↦ ((ρ - s ^ 2) / (1 - s ^ 2),
        -normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y),
        -normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y))) s :=
      (hasDerivAt_sub_sq_div_one_sub_sq ρ hs').continuousAt.prodMk
        (((continuousAt_normalQuantile huA).comp
          (f := fun s : ℝ ↦ ornsteinUhlenbeck s (A.indicator 1) y) hcA).neg.prodMk
          ((continuousAt_normalQuantile huB).comp
            (f := fun s : ℝ ↦ ornsteinUhlenbeck s (B.indicator 1) y) hcB).neg)
    exact ((continuousAt_upperOrthantProbability (p := ((ρ - s ^ 2) / (1 - s ^ 2),
      -normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y),
      -normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y))) ha).comp
        (f := fun s : ℝ ↦ ((ρ - s ^ 2) / (1 - s ^ 2),
          -normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y),
          -normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y))) h1).continuousWithinAt

theorem hasDerivAt_upperOrthantProbability_quantile {α κ μ : ℝ → ℝ} {α' κ' μ' t : ℝ}
    (hα : HasDerivAt α α' t) (hκ : HasDerivAt κ κ' t) (hμ : HasDerivAt μ μ' t)
    (hα1 : α t ∈ Ioo (-1 : ℝ) 1) (hκ1 : κ t ∈ Ioo 0 1) (hμ1 : μ t ∈ Ioo 0 1) :
    HasDerivAt (fun s ↦ upperOrthantProbability (α s) (-normalQuantile (κ s))
        (-normalQuantile (μ s)))
      (bivariateNormalPDF (α t) (normalQuantile (κ t)) (normalQuantile (μ t)) * α' +
        normalCdf ((normalQuantile (μ t) - α t * normalQuantile (κ t)) / √(1 - α t ^ 2)) * κ' +
        normalCdf ((normalQuantile (κ t) - α t * normalQuantile (μ t)) / √(1 - α t ^ 2)) *
          μ') t := by
  have hQκ : HasDerivAt (fun s ↦ -normalQuantile (κ s))
      (-((phi (normalQuantile (κ t)))⁻¹ * κ')) t :=
    ((hasDerivAt_normalQuantile hκ1).comp t hκ).neg
  have hQμ : HasDerivAt (fun s ↦ -normalQuantile (μ s))
      (-((phi (normalQuantile (μ t)))⁻¹ * μ')) t :=
    ((hasDerivAt_normalQuantile hμ1).comp t hμ).neg
  have h := hasDerivAt_upperOrthantProbability_comp hα hQκ hQμ hα1
  refine h.congr_deriv ?_
  rw [bivariateNormalPDF_neg, phi_neg, phi_neg]
  have e1 : 1 - normalCdf ((-normalQuantile (μ t) - α t * -normalQuantile (κ t)) /
      √(1 - α t ^ 2)) =
      normalCdf ((normalQuantile (μ t) - α t * normalQuantile (κ t)) / √(1 - α t ^ 2)) := by
    rw [← normalCdf_neg]
    congr 1
    ring
  have e2 : 1 - normalCdf ((-normalQuantile (κ t) - α t * -normalQuantile (μ t)) /
      √(1 - α t ^ 2)) =
      normalCdf ((normalQuantile (κ t) - α t * normalQuantile (μ t)) / √(1 - α t ^ 2)) := by
    rw [← normalCdf_neg]
    congr 1
    ring
  have h1 := (phi_pos (normalQuantile (κ t))).ne'
  have h2 := (phi_pos (normalQuantile (μ t))).ne'
  rw [e1, e2]
  field_simp

theorem integral_mul_timeDerivative_eq_sum {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hA1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A < 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {P : EuclideanSpace ℝ (Fin n) → ℝ} {R : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hPm : Measurable P) (hRm : ∀ i, Measurable (R i)) {M M' : ℝ} (hP : ∀ y, |P y| ≤ M)
    (hR : ∀ i y, |R i y * gradientOrnsteinUhlenbeck s A y (EuclideanSpace.basisFun (Fin n) ℝ i)|
      ≤ M')
    (hd : ∀ i y, HasDerivAt (fun θ : ℝ ↦ P (y + θ • EuclideanSpace.basisFun (Fin n) ℝ i))
      (R i y) 0) :
    s * ∫ y, P y * timeDerivativeOrnsteinUhlenbeck s A y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ y, ∑ i, R i y * gradientOrnsteinUhlenbeck s A y (EuclideanSpace.basisFun (Fin n) ℝ i)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hu : ∀ y, ornsteinUhlenbeck s (A.indicator 1) y ∈ Ioo 0 1 :=
    fun y ↦ ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y
  set C := s / √(1 - s ^ 2)
  have hC : 0 ≤ C := by have := hs.1; positivity
  have hg' : ∀ y i, |gradientOrnsteinUhlenbeck s A y (b i)| ≤ C := by
    intro y i
    refine (abs_gradientOrnsteinUhlenbeck_le hA hs' hs.1.le y (hu y) i).trans ?_
    have := phi_le (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y))
    have := phi_zero_le_half
    nlinarith
  have hM : ∀ y, 0 ≤ M := fun y ↦ (abs_nonneg _).trans (hP y)
  have hh : ∀ y i, |hessianOrnsteinUhlenbeck s A y (b i)| ≤ 2 * (s ^ 2 / (1 - s ^ 2)) :=
    fun y i ↦ abs_hessianOrnsteinUhlenbeck_le hs' y (b.orthonormal.1 i)
  have hbdd : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ}, Measurable f → (∀ y, |f y| ≤ K) →
      Integrable f (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    intro f K hf hK
    exact (integrable_const K).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hK y)
  have hgm : ∀ i, Measurable fun y ↦ gradientOrnsteinUhlenbeck s A y (b i) :=
    fun i ↦ measurable_gradientOrnsteinUhlenbeck hA s (b i)
  have hhm : ∀ i, Measurable fun y ↦ hessianOrnsteinUhlenbeck s A y (b i) :=
    fun i ↦ measurable_hessianOrnsteinUhlenbeck hA s (b i)
  have hibp : ∀ i, ∫ y, ⟪b i, y⟫ * (P y * gradientOrnsteinUhlenbeck s A y (b i))
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ y, (R i y * gradientOrnsteinUhlenbeck s A y (b i) +
        P y * hessianOrnsteinUhlenbeck s A y (b i)) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    intro i
    refine integral_inner_mul_eq_integral_deriv (b.orthonormal.1 i) (hPm.mul (hgm i))
      (((hRm i).mul (hgm i)).add (hPm.mul (hhm i))) (M := M * C)
      (M' := M' + M * (2 * (s ^ 2 / (1 - s ^ 2)))) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hP y) (hg' y i) (abs_nonneg _) (hM y)
    · refine (abs_add_le _ _).trans (add_le_add (hR i y) ?_)
      rw [abs_mul]
      exact mul_le_mul (hP y) (hh y i) (abs_nonneg _) (hM y)
    · have h3 := (hd i y).mul
        (hasDerivAt_gradientOrnsteinUhlenbeck_line hA hs' y (b.orthonormal.1 i))
      simp only [zero_smul, add_zero] at h3
      exact h3
  have hT : ∀ y, s * timeDerivativeOrnsteinUhlenbeck s A y =
      ∑ i, ⟪b i, y⟫ * gradientOrnsteinUhlenbeck s A y (b i) -
        ∑ i, hessianOrnsteinUhlenbeck s A y (b i) := fun y ↦
          mul_timeDerivativeOrnsteinUhlenbeck_eq hA hs' y
  have hint1 : ∀ i, Integrable (fun y ↦ ⟪b i, y⟫ * (P y * gradientOrnsteinUhlenbeck s A y (b i)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    intro i
    refine (integrable_inner_stdGaussian (b i)).mul_bdd (c := M * C)
      (hPm.mul (hgm i)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hP y) (hg' y i) (abs_nonneg _) (hM y)
  have hint2 : ∀ i, Integrable (fun y ↦ P y * hessianOrnsteinUhlenbeck s A y (b i))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    intro i
    refine hbdd (hPm.mul (hhm i)) (K := M * (2 * (s ^ 2 / (1 - s ^ 2)))) fun y ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (hP y) (hh y i) (abs_nonneg _) (hM y)
  have hint3 : ∀ i, Integrable (fun y ↦ R i y * gradientOrnsteinUhlenbeck s A y (b i))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    fun i ↦ hbdd ((hRm i).mul (hgm i)) (hR i)
  rw [← integral_const_mul]
  have e1 : (fun y ↦ s * (P y * timeDerivativeOrnsteinUhlenbeck s A y)) = fun y ↦
      ∑ i, ⟪b i, y⟫ * (P y * gradientOrnsteinUhlenbeck s A y (b i)) -
        ∑ i, P y * hessianOrnsteinUhlenbeck s A y (b i) := by
    ext y
    rw [show s * (P y * timeDerivativeOrnsteinUhlenbeck s A y) =
      P y * (s * timeDerivativeOrnsteinUhlenbeck s A y) by ring, hT y, mul_sub,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  change ∫ y, s * (P y * timeDerivativeOrnsteinUhlenbeck s A y)
    ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = _
  rw [e1, integral_sub (integrable_finsetSum _ fun i _ ↦ hint1 i)
    (integrable_finsetSum _ fun i _ ↦ hint2 i), integral_finsetSum _ fun i _ ↦ hint1 i,
    integral_finsetSum _ fun i _ ↦ hint2 i]
  simp_rw [hibp]
  have hint4 : ∀ i, Integrable (fun y ↦ R i y * gradientOrnsteinUhlenbeck s A y (b i) +
      P y * hessianOrnsteinUhlenbeck s A y (b i)) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    fun i ↦ (hint3 i).add (hint2 i)
  rw [← integral_finsetSum _ fun i _ ↦ hint4 i,
    ← integral_finsetSum _ fun i _ ↦ hint2 i,
    ← integral_sub (integrable_finsetSum _ fun i _ ↦ hint4 i)
      (integrable_finsetSum _ fun i _ ↦ hint2 i)]
  congr 1
  ext y
  rw [Finset.sum_add_distrib, add_sub_cancel_right]

theorem hasDerivAt_normalCdf_quantile_line {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hA1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A < 1)
    (hB0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real B)
    (hB1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real B < 1) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (a c : ℝ) (y e : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun θ : ℝ ↦ normalCdf ((normalQuantile
        (ornsteinUhlenbeck s (B.indicator 1) (y + θ • e)) -
          a * normalQuantile (ornsteinUhlenbeck s (A.indicator 1) (y + θ • e))) / c))
      (phi ((normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y) -
          a * normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) / c) *
        (((phi (normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y)))⁻¹ *
            gradientOrnsteinUhlenbeck s B y e -
          a * ((phi (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)))⁻¹ *
            gradientOrnsteinUhlenbeck s A y e)) / c)) 0 := by
  have hlA := hasDerivAt_ornsteinUhlenbeck_line hA hs y e
  have hlB := hasDerivAt_ornsteinUhlenbeck_line hB hs y e
  have hqA : HasDerivAt normalQuantile
      (phi (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)))⁻¹
      (ornsteinUhlenbeck s (A.indicator 1) (y + (0 : ℝ) • e)) := by
    rw [zero_smul, add_zero]
    exact hasDerivAt_normalQuantile (ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs y)
  have hqB : HasDerivAt normalQuantile
      (phi (normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y)))⁻¹
      (ornsteinUhlenbeck s (B.indicator 1) (y + (0 : ℝ) • e)) := by
    rw [zero_smul, add_zero]
    exact hasDerivAt_normalQuantile (ornsteinUhlenbeck_indicator_mem_Ioo hB hB0 hB1 hs y)
  have h := (hasDerivAt_normalCdf _).comp 0
    (((hqB.comp 0 hlB).sub ((hqA.comp 0 hlA).const_mul a)).div_const c)
  simp only [Function.comp_def, Pi.sub_apply, zero_smul, add_zero] at h
  exact h

theorem phi_div_mul_sub_mul_eq {a σ D X Y g h : ℝ} (hσ : 0 < σ) (hX : 0 < phi X)
    (hY : 0 < phi Y) (hD : phi X * phi ((Y - a * X) / σ) = σ * D) :
    phi ((Y - a * X) / σ) * (((phi Y)⁻¹ * h - a * ((phi X)⁻¹ * g)) / σ) * g =
      D * (g / phi X * (h / phi Y) - a * (g / phi X) ^ 2) := by
  have hφ : phi ((Y - a * X) / σ) = σ * D / phi X := by
    rw [eq_div_iff hX.ne']
    linarith [hD]
  rw [hφ]
  field_simp

theorem sum_sq_div_le {g : Fin n → ℝ} {c p : ℝ} (hp : 0 < p) (h : ∑ i, g i ^ 2 ≤ c * p ^ 2) :
    ∑ i, (g i / p) ^ 2 ≤ c := by
  simp_rw [div_pow]
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  exact h

theorem sum_pair_terms_le {a D c : ℝ} {ξ η : Fin n → ℝ} (hD : 0 ≤ D) (ha : a ≤ 1)
    (hξ : ∑ i, ξ i ^ 2 ≤ c) (hη : ∑ i, η i ^ 2 ≤ c) :
    ∑ i, D * (ξ i * η i - a * ξ i ^ 2) + ∑ i, D * (η i * ξ i - a * η i ^ 2) ≤
      D * (1 - a) * (2 * c) := by
  have key : ∀ i, D * (ξ i * η i - a * ξ i ^ 2) + D * (η i * ξ i - a * η i ^ 2) ≤
      D * (1 - a) * (ξ i ^ 2 + η i ^ 2) := by
    intro i
    have h1 : 2 * (ξ i * η i) ≤ ξ i ^ 2 + η i ^ 2 := by nlinarith [sq_nonneg (ξ i - η i)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hD]
  rw [← Finset.sum_add_distrib]
  have hDa : 0 ≤ D * (1 - a) := mul_nonneg hD (by linarith)
  calc ∑ i, (D * (ξ i * η i - a * ξ i ^ 2) + D * (η i * ξ i - a * η i ^ 2))
      ≤ ∑ i, D * (1 - a) * (ξ i ^ 2 + η i ^ 2) := Finset.sum_le_sum fun i _ ↦ key i
    _ = D * (1 - a) * (∑ i, ξ i ^ 2 + ∑ i, η i ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ D * (1 - a) * (2 * c) := mul_le_mul_of_nonneg_left (by linarith) hDa

theorem abs_pair_term_le {a D c ξ η M : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hD0 : 0 ≤ D)
    (hD : D ≤ M) (hξ : ξ ^ 2 ≤ c) (hη : η ^ 2 ≤ c) :
    |D * (ξ * η - a * ξ ^ 2)| ≤ M * (2 * c) := by
  have h1 : |ξ * η - a * ξ ^ 2| ≤ 2 * c := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (ξ - η), sq_nonneg (ξ + η),
      mul_nonneg ha0 (sq_nonneg ξ), mul_le_mul_of_nonneg_right ha1 (sq_nonneg ξ)]
  rw [abs_mul, abs_of_nonneg hD0]
  exact mul_le_mul hD h1 (abs_nonneg _) (hD0.trans hD)

theorem interpolationPair_pointwise_nonpos {ρ s a σ D X Y : ℝ} {g h : Fin n → ℝ}
    (hρ1 : ρ < 1) (hs : s ∈ Ioo (0 : ℝ) 1) (ha : a = (ρ - s ^ 2) / (1 - s ^ 2)) (hσ : 0 < σ)
    (hX : 0 < phi X) (hY : 0 < phi Y) (hD0 : 0 ≤ D)
    (hDX : phi X * phi ((Y - a * X) / σ) = σ * D) (hDY : phi Y * phi ((X - a * Y) / σ) = σ * D)
    (hg : ∑ i, g i ^ 2 ≤ s ^ 2 / (1 - s ^ 2) * phi X ^ 2)
    (hh : ∑ i, h i ^ 2 ≤ s ^ 2 / (1 - s ^ 2) * phi Y ^ 2) :
    D * (-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2) +
      (∑ i, phi ((Y - a * X) / σ) * (((phi Y)⁻¹ * h i - a * ((phi X)⁻¹ * g i)) / σ) * g i +
        ∑ i, phi ((X - a * Y) / σ) * (((phi X)⁻¹ * g i - a * ((phi Y)⁻¹ * h i)) / σ) * h i) /
          s ≤ 0 := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one h1]
    linarith
  have e1 : ∀ i, phi ((Y - a * X) / σ) * (((phi Y)⁻¹ * h i - a * ((phi X)⁻¹ * g i)) / σ) * g i =
      D * (g i / phi X * (h i / phi Y) - a * (g i / phi X) ^ 2) :=
    fun i ↦ phi_div_mul_sub_mul_eq hσ hX hY hDX
  have e2 : ∀ i, phi ((X - a * Y) / σ) * (((phi X)⁻¹ * g i - a * ((phi Y)⁻¹ * h i)) / σ) * h i =
      D * (h i / phi Y * (g i / phi X) - a * (h i / phi Y) ^ 2) :=
    fun i ↦ phi_div_mul_sub_mul_eq hσ hY hX hDY
  simp_rw [e1, e2]
  have hsum := sum_pair_terms_le (ξ := fun i ↦ g i / phi X) (η := fun i ↦ h i / phi Y) hD0 ha1
    (sum_sq_div_le hX hg) (sum_sq_div_le hY hh)
  have key : D * (-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2) +
      D * (1 - a) * (2 * (s ^ 2 / (1 - s ^ 2))) / s = 0 := by
    rw [ha]
    field_simp
    ring
  have hdiv := div_le_div_of_nonneg_right hsum hs.1.le
  linarith

theorem abs_timeDerivativeOrnsteinUhlenbeck_le_of_sq_le {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hA1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A < 1) {ρ s : ℝ} (hρ1 : ρ < 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hsq : s ^ 2 ≤ ρ) (y : EuclideanSpace ℝ (Fin n)) :
    |timeDerivativeOrnsteinUhlenbeck s A y| ≤ n / √(1 - ρ) * ‖y‖ + 2 * n / (1 - ρ) := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hρ1' : 0 < 1 - ρ := by linarith
  have h1s : 1 - ρ ≤ 1 - s ^ 2 := by linarith
  have hu := ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y
  refine (abs_timeDerivativeOrnsteinUhlenbeck_le hA hs y hu).trans ?_
  have hc : √(1 - ρ) ≤ √(1 - s ^ 2) := Real.sqrt_le_sqrt h1s
  have hcp : 0 < √(1 - ρ) := Real.sqrt_pos.2 hρ1'
  have e1 : n * ‖y‖ / √(1 - s ^ 2) ≤ n / √(1 - ρ) * ‖y‖ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hcp hc
  have e2 : 2 * n * s / (1 - s ^ 2) ≤ 2 * n / (1 - ρ) := by
    rw [div_le_div_iff₀ (by linarith) hρ1']
    have h3 : s * (1 - ρ) ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have : (0 : ℝ) ≤ 2 * n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 this]
  linarith

theorem integrable_mul_timeDerivativeOrnsteinUhlenbeck {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hA1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A < 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {P : EuclideanSpace ℝ (Fin n) → ℝ} (hPm : Measurable P) (hP : ∀ y, |P y| ≤ 1) :
    Integrable (fun y ↦ P y * timeDerivativeOrnsteinUhlenbeck s A y)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hb : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * n * s / (1 - s ^ 2) +
      n / √(1 - s ^ 2) * ‖y‖) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (integrable_const _).add ((IsGaussian.integrable_id.norm).const_mul _)
  refine hb.mono' (hPm.mul (measurable_timeDerivativeOrnsteinUhlenbeck hA s)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hT := abs_timeDerivativeOrnsteinUhlenbeck_le hA hs y
    (ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y)
  have h0 := abs_nonneg (timeDerivativeOrnsteinUhlenbeck s A y)
  have e : (n : ℝ) * ‖y‖ / √(1 - s ^ 2) = n / √(1 - s ^ 2) * ‖y‖ := by ring
  calc |P y| * |timeDerivativeOrnsteinUhlenbeck s A y| ≤
      1 * |timeDerivativeOrnsteinUhlenbeck s A y| := mul_le_mul_of_nonneg_right (hP y) h0
    _ ≤ 2 * n * s / (1 - s ^ 2) + n / √(1 - s ^ 2) * ‖y‖ := by rw [one_mul]; linarith

theorem hasDerivAt_semigroupInterpolationPair {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hA1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A < 1)
    (hB0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real B)
    (hB1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real B < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 √ρ) :
    HasDerivAt (semigroupInterpolationPair ρ A B)
      (∫ y, interpolationPairDerivative ρ A B s₀ y ∂stdGaussian (EuclideanSpace ℝ (Fin n)))
        s₀ := by
  set ε := min s₀ (√ρ - s₀)
  have hε : 0 < ε := lt_min hs₀.1 (by linarith [hs₀.2])
  have hball : ∀ s ∈ Metric.ball s₀ ε, s ∈ Ioo 0 √ρ := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have h1 := min_le_left s₀ (√ρ - s₀)
    have h2 := min_le_right s₀ (√ρ - s₀)
    exact ⟨by linarith, by linarith⟩
  have hIcc : ∀ s ∈ Metric.ball s₀ ε, s ∈ Icc 0 √ρ := fun s hs ↦
    ⟨(hball s hs).1.le, (hball s hs).2.le⟩
  have hρ1 : 0 < 1 - ρ := by linarith [hρ.2]
  have hsq : ∀ s ∈ Metric.ball s₀ ε, s ^ 2 ≤ ρ := by
    intro s hs
    have := pow_le_pow_left₀ (hball s hs).1.le (hball s hs).2.le 2
    rwa [Real.sq_sqrt hρ.1.le] at this
  set K := 1 / (2 * π * √(1 - ρ ^ 2)) * (2 / (1 - ρ) ^ 2) + 2 * (2 * n / (1 - ρ))
  set L := 2 * (n / √(1 - ρ))
  unfold semigroupInterpolationPair
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (F := fun s y ↦ upperOrthantProbability ((ρ - s ^ 2) / (1 - s ^ 2))
      (-normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y))
      (-normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y)))
    (F' := fun s y ↦ interpolationPairDerivative ρ A B s y)
    (bound := fun y : EuclideanSpace ℝ (Fin n) ↦ K + L * ‖y‖)
    (Metric.ball_mem_nhds s₀ hε) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    exact (measurable_upperOrthant_quantile hA hB (sub_sq_div_one_sub_sq_mem_Ioo hρ
      (hIcc s hs)) s).aestronglyMeasurable
  · exact integrable_upperOrthant_quantile hA hB
      (sub_sq_div_one_sub_sq_mem_Ioo hρ (hIcc s₀ (Metric.mem_ball_self hε))) s₀
  · have hXm := measurable_normalQuantile.comp (measurable_ornsteinUhlenbeck_indicator hA s₀)
    have hYm := measurable_normalQuantile.comp (measurable_ornsteinUhlenbeck_indicator hB s₀)
    refine Measurable.aestronglyMeasurable ?_
    unfold interpolationPairDerivative
    refine ((((continuous_bivariateNormalPDF_pair _).measurable.comp
      (hXm.prodMk hYm)).mul_const _).add ?_).add ?_
    · exact (continuous_normalCdf.measurable.comp ((hYm.sub (hXm.const_mul _)).div_const _)).mul
        (measurable_timeDerivativeOrnsteinUhlenbeck hA s₀)
    · exact (continuous_normalCdf.measurable.comp ((hXm.sub (hYm.const_mul _)).div_const _)).mul
        (measurable_timeDerivativeOrnsteinUhlenbeck hB s₀)
  · refine ae_of_all _ fun y s hs ↦ ?_
    have hsI := hball s hs
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hsI.1], lt_trans hsI.2 (sqrt_lt_one hρ)⟩
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hsI.1, hs'.2⟩
    have ha := sub_sq_div_one_sub_sq_mem_Icc hρ (hIcc s hs)
    have ha' := sub_sq_div_one_sub_sq_mem_Ioo hρ (hIcc s hs)
    have h1s : 1 - ρ ≤ 1 - s ^ 2 := by linarith [hsq s hs]
    have hd1 : bivariateNormalPDF ((ρ - s ^ 2) / (1 - s ^ 2))
        (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y))
        (normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y)) ≤
          1 / (2 * π * √(1 - ρ ^ 2)) := by
      refine (bivariateNormalPDF_le ha' _ _).trans ?_
      have : 1 - ρ ^ 2 ≤ 1 - ((ρ - s ^ 2) / (1 - s ^ 2)) ^ 2 := by
        have := pow_le_pow_left₀ ha.1 ha.2 2
        linarith
      have h2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
      gcongr
    have hd0 := (bivariateNormalPDF_pos ha' (normalQuantile
      (ornsteinUhlenbeck s (A.indicator 1) y))
      (normalQuantile (ornsteinUhlenbeck s (B.indicator 1) y))).le
    have hα : |-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2| ≤ 2 / (1 - ρ) ^ 2 := by
      have h1s' : 0 < 1 - s ^ 2 := by linarith
      rw [abs_div, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hsI.1.le) hρ1.le),
        abs_of_pos (pow_pos h1s' 2)]
      have h2 : (1 - ρ) ^ 2 ≤ (1 - s ^ 2) ^ 2 := pow_le_pow_left₀ hρ1.le h1s 2
      rw [div_le_div_iff₀ (pow_pos h1s' 2) (pow_pos hρ1 2)]
      have : 2 * s * (1 - ρ) ≤ 2 := by nlinarith [hsI.1, hs'.2]
      nlinarith [sq_nonneg (1 - ρ)]
    have hTA := abs_timeDerivativeOrnsteinUhlenbeck_le_of_sq_le hA hA0 hA1 hρ.2 hs1 (hsq s hs) y
    have hTB := abs_timeDerivativeOrnsteinUhlenbeck_le_of_sq_le hB hB0 hB1 hρ.2 hs1 (hsq s hs) y
    have hy := norm_nonneg y
    unfold interpolationPairDerivative
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_nonneg (normalCdf_nonneg _),
      abs_of_nonneg (normalCdf_nonneg _)]
    calc _ ≤ 1 / (2 * π * √(1 - ρ ^ 2)) * (2 / (1 - ρ) ^ 2) +
          1 * (n / √(1 - ρ) * ‖y‖ + 2 * n / (1 - ρ)) +
          1 * (n / √(1 - ρ) * ‖y‖ + 2 * n / (1 - ρ)) :=
        add_le_add (add_le_add (mul_le_mul hd1 hα (abs_nonneg _) (by positivity))
          (mul_le_mul (normalCdf_le_one _) hTA (abs_nonneg _) zero_le_one))
          (mul_le_mul (normalCdf_le_one _) hTB (abs_nonneg _) zero_le_one)
      _ = K + L * ‖y‖ := by simp only [K, L]; ring
  · exact ((integrable_const K).add ((IsGaussian.integrable_id.norm).const_mul L))
  · refine ae_of_all _ fun y s hs ↦ ?_
    have hsI := hball s hs
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hsI.1], lt_trans hsI.2 (sqrt_lt_one hρ)⟩
    exact hasDerivAt_upperOrthantProbability_quantile (hasDerivAt_sub_sq_div_one_sub_sq ρ hs')
      (hasDerivAt_ornsteinUhlenbeck_time hA hs' y) (hasDerivAt_ornsteinUhlenbeck_time hB hs' y)
      (sub_sq_div_one_sub_sq_mem_Ioo hρ (hIcc s hs))
      (ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y)
      (ornsteinUhlenbeck_indicator_mem_Ioo hB hB0 hB1 hs' y)

theorem integral_interpolationPairDerivative_nonpos {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hA1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A < 1)
    (hB0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real B)
    (hB1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real B < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo 0 √ρ) :
    ∫ y, interpolationPairDerivative ρ A B s y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ 0 := by
  have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_trans hs.2 (sqrt_lt_one hρ)⟩
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs1.2⟩
  have hsI : s ∈ Icc 0 √ρ := ⟨hs.1.le, hs.2.le⟩
  have ha := sub_sq_div_one_sub_sq_mem_Icc hρ hsI
  have ha' := sub_sq_div_one_sub_sq_mem_Ioo hρ hsI
  have ha1 : (ρ - s ^ 2) / (1 - s ^ 2) ≤ 1 := by linarith [ha.2, hρ.2]
  set a := (ρ - s ^ 2) / (1 - s ^ 2) with hadef
  set σ := √(1 - a ^ 2) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 (one_sub_sq_pos ha')
  set u := ornsteinUhlenbeck s (A.indicator 1)
  set w := ornsteinUhlenbeck s (B.indicator 1)
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set c := s ^ 2 / (1 - s ^ 2)
  have hu : ∀ y, u y ∈ Ioo 0 1 := fun y ↦ ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y
  have hw : ∀ y, w y ∈ Ioo 0 1 := fun y ↦ ornsteinUhlenbeck_indicator_mem_Ioo hB hB0 hB1 hs' y
  have hXm : Measurable fun y ↦ normalQuantile (u y) :=
    measurable_normalQuantile.comp (measurable_ornsteinUhlenbeck_indicator hA s)
  have hYm : Measurable fun y ↦ normalQuantile (w y) :=
    measurable_normalQuantile.comp (measurable_ornsteinUhlenbeck_indicator hB s)
  have hgA : ∀ y, ∑ i, gradientOrnsteinUhlenbeck s A y (b i) ^ 2 ≤
      c * phi (normalQuantile (u y)) ^ 2 := fun y ↦
        sum_sq_gradientOrnsteinUhlenbeck_le hA hs' y (hu y)
  have hgB : ∀ y, ∑ i, gradientOrnsteinUhlenbeck s B y (b i) ^ 2 ≤
      c * phi (normalQuantile (w y)) ^ 2 := fun y ↦
        sum_sq_gradientOrnsteinUhlenbeck_le hB hs' y (hw y)
  have hξ : ∀ y i, (gradientOrnsteinUhlenbeck s A y (b i) / phi (normalQuantile (u y))) ^ 2 ≤ c :=
    fun y i ↦ (Finset.single_le_sum (f := fun j ↦ (gradientOrnsteinUhlenbeck s A y (b j) /
      phi (normalQuantile (u y))) ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (sum_sq_div_le (phi_pos _) (hgA y))
  have hη : ∀ y i, (gradientOrnsteinUhlenbeck s B y (b i) / phi (normalQuantile (w y))) ^ 2 ≤ c :=
    fun y i ↦ (Finset.single_le_sum (f := fun j ↦ (gradientOrnsteinUhlenbeck s B y (b j) /
      phi (normalQuantile (w y))) ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (sum_sq_div_le (phi_pos _) (hgB y))
  set D : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    bivariateNormalPDF a (normalQuantile (u y)) (normalQuantile (w y))
  have hD0 : ∀ y, 0 ≤ D y := fun y ↦ (bivariateNormalPDF_pos ha' _ _).le
  have hDle : ∀ y, D y ≤ 1 / (2 * π * σ) := fun y ↦ bivariateNormalPDF_le ha' _ _
  have hDX : ∀ y, phi (normalQuantile (u y)) *
      phi ((normalQuantile (w y) - a * normalQuantile (u y)) / σ) = σ * D y :=
    fun y ↦ phi_mul_phi_eq_bivariateNormalPDF ha' _ _
  have hDY : ∀ y, phi (normalQuantile (w y)) *
      phi ((normalQuantile (u y) - a * normalQuantile (w y)) / σ) = σ * D y := by
    intro y
    rw [phi_mul_phi_eq_bivariateNormalPDF ha', bivariateNormalPDF_comm]
  set PA : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    normalCdf ((normalQuantile (w y) - a * normalQuantile (u y)) / σ)
  set PB : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    normalCdf ((normalQuantile (u y) - a * normalQuantile (w y)) / σ)
  set RA : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i y ↦
    phi ((normalQuantile (w y) - a * normalQuantile (u y)) / σ) *
      (((phi (normalQuantile (w y)))⁻¹ * gradientOrnsteinUhlenbeck s B y (b i) -
        a * ((phi (normalQuantile (u y)))⁻¹ * gradientOrnsteinUhlenbeck s A y (b i))) / σ)
  set RB : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i y ↦
    phi ((normalQuantile (u y) - a * normalQuantile (w y)) / σ) *
      (((phi (normalQuantile (u y)))⁻¹ * gradientOrnsteinUhlenbeck s A y (b i) -
        a * ((phi (normalQuantile (w y)))⁻¹ * gradientOrnsteinUhlenbeck s B y (b i))) / σ)
  have hPAm : Measurable PA :=
    continuous_normalCdf.measurable.comp ((hYm.sub (hXm.const_mul a)).div_const σ)
  have hPBm : Measurable PB :=
    continuous_normalCdf.measurable.comp ((hXm.sub (hYm.const_mul a)).div_const σ)
  have hgAm : ∀ i, Measurable fun y ↦ gradientOrnsteinUhlenbeck s A y (b i) :=
    fun i ↦ measurable_gradientOrnsteinUhlenbeck hA s (b i)
  have hgBm : ∀ i, Measurable fun y ↦ gradientOrnsteinUhlenbeck s B y (b i) :=
    fun i ↦ measurable_gradientOrnsteinUhlenbeck hB s (b i)
  have hRAm : ∀ i, Measurable (RA i) := fun i ↦
    (continuous_phi.measurable.comp ((hYm.sub (hXm.const_mul a)).div_const σ)).mul
      ((((continuous_phi.measurable.comp hYm).inv.mul (hgBm i)).sub
        (((continuous_phi.measurable.comp hXm).inv.mul (hgAm i)).const_mul a)).div_const σ)
  have hRBm : ∀ i, Measurable (RB i) := fun i ↦
    (continuous_phi.measurable.comp ((hXm.sub (hYm.const_mul a)).div_const σ)).mul
      ((((continuous_phi.measurable.comp hXm).inv.mul (hgAm i)).sub
        (((continuous_phi.measurable.comp hYm).inv.mul (hgBm i)).const_mul a)).div_const σ)
  have eA : ∀ i y, RA i y * gradientOrnsteinUhlenbeck s A y (b i) =
      D y * (gradientOrnsteinUhlenbeck s A y (b i) / phi (normalQuantile (u y)) *
        (gradientOrnsteinUhlenbeck s B y (b i) / phi (normalQuantile (w y))) -
        a * (gradientOrnsteinUhlenbeck s A y (b i) / phi (normalQuantile (u y))) ^ 2) :=
    fun i y ↦ phi_div_mul_sub_mul_eq hσ (phi_pos _) (phi_pos _) (hDX y)
  have eB : ∀ i y, RB i y * gradientOrnsteinUhlenbeck s B y (b i) =
      D y * (gradientOrnsteinUhlenbeck s B y (b i) / phi (normalQuantile (w y)) *
        (gradientOrnsteinUhlenbeck s A y (b i) / phi (normalQuantile (u y))) -
        a * (gradientOrnsteinUhlenbeck s B y (b i) / phi (normalQuantile (w y))) ^ 2) :=
    fun i y ↦ phi_div_mul_sub_mul_eq hσ (phi_pos _) (phi_pos _) (hDY y)
  have hRA : ∀ i y, |RA i y * gradientOrnsteinUhlenbeck s A y (b i)| ≤
      1 / (2 * π * σ) * (2 * c) := by
    intro i y
    rw [eA]
    exact abs_pair_term_le ha.1 ha1 (hD0 y) (hDle y) (hξ y i) (hη y i)
  have hRB : ∀ i y, |RB i y * gradientOrnsteinUhlenbeck s B y (b i)| ≤
      1 / (2 * π * σ) * (2 * c) := by
    intro i y
    rw [eB]
    exact abs_pair_term_le ha.1 ha1 (hD0 y) (hDle y) (hη y i) (hξ y i)
  have hPA : ∀ y, |PA y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (normalCdf_nonneg _)]
    exact normalCdf_le_one _
  have hPB : ∀ y, |PB y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (normalCdf_nonneg _)]
    exact normalCdf_le_one _
  have hIA := integral_mul_timeDerivative_eq_sum hA hA0 hA1 hs1 hPAm hRAm hPA hRA
    (fun i y ↦ hasDerivAt_normalCdf_quantile_line hA hB hA0 hA1 hB0 hB1 hs' a σ y (b i))
  have hIB := integral_mul_timeDerivative_eq_sum hB hB0 hB1 hs1 hPBm hRBm hPB hRB
    (fun i y ↦ hasDerivAt_normalCdf_quantile_line hB hA hB0 hB1 hA0 hA1 hs' a σ y (b i))
  have hbdd : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ}, Measurable f → (∀ y, |f y| ≤ K) →
      Integrable f (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    intro f K hf hK
    exact (integrable_const K).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hK y)
  have hDm : Measurable D := by
    have h := (continuous_bivariateNormalPDF_pair a).measurable.comp (hXm.prodMk hYm)
    exact h
  have hD1 : Integrable (fun y ↦ D y * (-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    hbdd (hDm.mul_const _) (K := 1 / (2 * π * σ) * |-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2|)
      fun y ↦ by
        rw [abs_mul, abs_of_nonneg (hD0 y)]
        exact mul_le_mul_of_nonneg_right (hDle y) (abs_nonneg _)
  have hD2 := integrable_mul_timeDerivativeOrnsteinUhlenbeck hA hA0 hA1 hs1 hPAm hPA
  have hD3 := integrable_mul_timeDerivativeOrnsteinUhlenbeck hB hB0 hB1 hs1 hPBm hPB
  have hSA : Integrable (fun y ↦ ∑ i, RA i y * gradientOrnsteinUhlenbeck s A y (b i))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integrable_finsetSum _ fun i _ ↦ hbdd ((hRAm i).mul (hgAm i)) (hRA i)
  have hSB : Integrable (fun y ↦ ∑ i, RB i y * gradientOrnsteinUhlenbeck s B y (b i))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integrable_finsetSum _ fun i _ ↦ hbdd ((hRBm i).mul (hgBm i)) (hRB i)
  have e1 : ∫ y, interpolationPairDerivative ρ A B s y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ y, D y * (-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) +
        ∫ y, PA y * timeDerivativeOrnsteinUhlenbeck s A y
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) +
        ∫ y, PB y * timeDerivativeOrnsteinUhlenbeck s B y
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [← integral_add hD1 hD2, ← integral_add (f := fun y ↦
      D y * (-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2) + PA y * timeDerivativeOrnsteinUhlenbeck s A y)
      (hD1.add hD2) hD3]
    rfl
  have e2 : ∫ y, PA y * timeDerivativeOrnsteinUhlenbeck s A y
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (∫ y, ∑ i, RA i y * gradientOrnsteinUhlenbeck s A y (b i)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) / s :=
    eq_div_of_mul_eq hs.1.ne' (by rw [mul_comm]; exact hIA)
  have e3 : ∫ y, PB y * timeDerivativeOrnsteinUhlenbeck s B y
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (∫ y, ∑ i, RB i y * gradientOrnsteinUhlenbeck s B y (b i)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) / s :=
    eq_div_of_mul_eq hs.1.ne' (by rw [mul_comm]; exact hIB)
  rw [e1, e2, e3, ← integral_div, ← integral_div, ← integral_add hD1 (hSA.div_const s),
    ← integral_add (f := fun y ↦ D y * (-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2) +
      (∑ i, RA i y * gradientOrnsteinUhlenbeck s A y (b i)) / s)
      (hD1.add (hSA.div_const s)) (hSB.div_const s)]
  refine integral_nonpos fun y ↦ ?_
  have hp := interpolationPair_pointwise_nonpos
    (g := fun i ↦ gradientOrnsteinUhlenbeck s A y (b i))
    (h := fun i ↦ gradientOrnsteinUhlenbeck s B y (b i)) hρ.2 hs1 hadef hσ (phi_pos _)
    (phi_pos _) (hD0 y) (hDX y) (hDY y) (hgA y) (hgB y)
  rw [add_div, ← add_assoc] at hp
  exact hp

theorem antitoneOn_semigroupInterpolationPair {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hA1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A < 1)
    (hB0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real B)
    (hB1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real B < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    AntitoneOn (semigroupInterpolationPair ρ A B) (Icc 0 √ρ) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 √ρ)
    (continuousOn_semigroupInterpolationPair hA hB hA0 hA1 hB0 hB1 hρ) (fun s hs ↦ ?_)
    (fun s hs ↦ ?_)
  · rw [interior_Icc] at hs
    exact (hasDerivAt_semigroupInterpolationPair hA hB hA0 hA1 hB0 hB1 hρ
      hs).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hs
    rw [(hasDerivAt_semigroupInterpolationPair hA hB hA0 hA1 hB0 hB1 hρ hs).deriv]
    exact integral_interpolationPairDerivative_nonpos hA hB hA0 hA1 hB0 hB1 hρ hs

theorem integral_indicator_mul_ornsteinUhlenbeck_le {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real A)
    (hA1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A < 1)
    (hB0 : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real B)
    (hB1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real B < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∫ x, A.indicator 1 x * ornsteinUhlenbeck ρ (B.indicator 1) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      upperOrthantProbability ρ (-normalQuantile ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A))
        (-normalQuantile ((stdGaussian (EuclideanSpace ℝ (Fin n))).real B)) := by
  rw [← semigroupInterpolationPair_sqrt hA hB hA0 hA1 hB0 hB1 hρ,
    ← semigroupInterpolationPair_zero hA hB]
  exact antitoneOn_semigroupInterpolationPair hA hB hA0 hA1 hB0 hB1 hρ
    ⟨le_rfl, Real.sqrt_nonneg _⟩ ⟨Real.sqrt_nonneg _, le_rfl⟩ (Real.sqrt_nonneg _)

end B0124
