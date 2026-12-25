module

public import B0124.Simplex.Law

@[expose] public section

namespace B0124

open B0070 (ornsteinUhlenbeck noiseStability halfSpace)

open MeasureTheory ProbabilityTheory Real Set Filter Topology Finset WithLp
open scoped RealInnerProductSpace

theorem integral_prod_indicator_correlated {n : ℕ} {ρ : ℝ} (hρ : ρ ^ 2 < 1) (j i : Fin (n + 1))
    (p : ℝ × ℝ) :
    ∫ q, (if j < i then (Iio p.1).indicator (1 : ℝ → ℝ) q.1 else (Iic p.1).indicator 1 q.1) *
      (if j < i then (Iio (ρ * p.1 + √(1 - ρ ^ 2) * p.2)).indicator (1 : ℝ → ℝ)
          (ρ * q.1 + √(1 - ρ ^ 2) * q.2)
        else (Iic (ρ * p.1 + √(1 - ρ ^ 2) * p.2)).indicator 1 (ρ * q.1 + √(1 - ρ ^ 2) * q.2))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      bivariateNormalLowerOrthant ρ p.1 (ρ * p.1 + √(1 - ρ ^ 2) * p.2) := by
  split_ifs with hji
  · rw [integral_prod, bivariateNormalLowerOrthant_eq_integral_Iio hρ]
    refine integrable_of_abs_le ?_ fun q ↦ abs_indicator_one_mul_le _ _ _ _
    exact ((measurable_one.indicator measurableSet_Iio).comp measurable_fst).mul
      ((measurable_one.indicator measurableSet_Iio).comp (by fun_prop))
  · rw [integral_prod, bivariateNormalLowerOrthant_eq_integral hρ]
    refine integrable_of_abs_le ?_ fun q ↦ abs_indicator_one_mul_le _ _ _ _
    exact ((measurable_one.indicator measurableSet_Iic).comp measurable_fst).mul
      ((measurable_one.indicator measurableSet_Iic).comp (by fun_prop))

theorem bivariateNormalLowerOrthant_le_one (ρ x y : ℝ) : bivariateNormalLowerOrthant ρ x y ≤ 1 := by
  linarith [bivariateNormalLowerOrthant_le_left ρ x y, gaussianTail_nonneg x]

theorem integral_pi_indicator_simplexCell {n : ℕ} {ρ : ℝ} (hρ : ρ ^ 2 < 1) (i : Fin (n + 1)) :
    ∫ g, ∫ h, (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator
        (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (toLp 2 g) *
      (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator 1
        (ρ • toLp 2 g + √(1 - ρ ^ 2) • toLp 2 h)
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
      ∫ g, ∫ h, bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = √(1 - ρ ^ 2) := ⟨_, rfl⟩
  have hJ := fun (p : ℝ × ℝ) (j : Fin (n + 1)) ↦ integral_prod_indicator_correlated hρ j i p
  rw [← hσ] at hJ ⊢
  set C := simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i with hC
  have hCm : MeasurableSet C := measurableSet_simplexCell _ i
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1) → ℝ × ℝ → ℝ × ℝ → ℝ, c = fun j q p ↦
      (if j < i then (Iio p.1).indicator (1 : ℝ → ℝ) q.1 else (Iic p.1).indicator 1 q.1) *
        (if j < i then (Iio (ρ * p.1 + σ * p.2)).indicator (1 : ℝ → ℝ) (ρ * q.1 + σ * q.2)
          else (Iic (ρ * p.1 + σ * p.2)).indicator 1 (ρ * q.1 + σ * q.2)) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : (Fin (n + 1) → ℝ × ℝ) → ℝ, H = fun ω ↦
      C.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (toLp 2 fun j ↦ (ω j).1) *
        C.indicator 1 (toLp 2 fun j ↦ ρ * (ω j).1 + σ * (ω j).2) := ⟨_, rfl⟩
  have hHm : Measurable H := by
    rw [hH]
    exact ((measurable_one.indicator hCm).comp ((measurable_toLp 2 _).comp
      (measurable_pi_iff.2 fun j ↦ (measurable_pi_apply j).fst))).mul
      ((measurable_one.indicator hCm).comp ((measurable_toLp 2 _).comp
        (measurable_pi_iff.2 fun j ↦ (measurable_const.mul (measurable_pi_apply j).fst).add
          (measurable_const.mul (measurable_pi_apply j).snd))))
  have hHb : ∀ ω, |H ω| ≤ 1 := fun ω ↦ by rw [hH]; exact abs_indicator_one_mul_le _ _ _ _
  have hHc : ∀ ω, H ω = ∏ j, c j (ω j) (ω i) := fun ω ↦ by
    rw [hH, hc]
    dsimp only
    rw [hC, indicator_simplexCell_eq_prod, indicator_simplexCell_eq_prod,
      ← prod_mul_distrib]
  have hm2 : Measurable fun gh : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
      C.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (toLp 2 gh.1) *
        C.indicator 1 (ρ • toLp 2 gh.1 + σ • toLp 2 gh.2) :=
    ((measurable_one.indicator hCm).comp ((measurable_toLp 2 _).comp measurable_fst)).mul
      ((measurable_one.indicator hCm).comp (by fun_prop))
  have h1 : ∫ g, ∫ h, C.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (toLp 2 g) *
      C.indicator 1 (ρ • toLp 2 g + σ • toLp 2 h)
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
      ∫ ω, H ω ∂Measure.pi (fun _ : Fin (n + 1) ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [← integral_prod (f := fun gh : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
      C.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (toLp 2 gh.1) *
        C.indicator 1 (ρ • toLp 2 gh.1 + σ • toLp 2 gh.2))
      (integrable_of_abs_le hm2 fun _ ↦ abs_indicator_one_mul_le _ _ _ _),
      ← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (n + 1))
        (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)).integral_comp']
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    rw [hH]
    dsimp only
    congr 2
  have hsymm : ∀ (p : ℝ × ℝ) (f : Fin n → ℝ × ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) i).symm (p, f) =
        Fin.insertNth i p f := fun p f ↦ rfl
  have hint3 : Integrable (fun y : (ℝ × ℝ) × (Fin n → ℝ × ℝ) ↦
      H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) i).symm y))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))) :=
    integrable_of_abs_le (hHm.comp (MeasurableEquiv.measurable _)) fun _ ↦ hHb _
  have hcii : ∀ p : ℝ × ℝ, c i p p = 1 := fun p ↦ by
    rw [hc]
    simp only [lt_irrefl, ite_false]
    rw [Set.indicator_of_mem (show p.1 ∈ Iic p.1 from le_rfl),
      Set.indicator_of_mem (show ρ * p.1 + σ * p.2 ∈ Iic (ρ * p.1 + σ * p.2) from le_rfl)]
    simp
  have h2 : ∫ ω, H ω
      ∂Measure.pi (fun _ : Fin (n + 1) ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ p, bivariateNormalLowerOrthant ρ p.1 (ρ * p.1 + σ * p.2) ^ n
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [← ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) i).symm).integral_comp',
      integral_prod _ hint3]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    have hpt : ∀ f : Fin n → ℝ × ℝ,
        H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) i).symm (p, f)) =
          ∏ m, c (i.succAbove m) (f m) p := fun f ↦ by
      rw [hsymm, hHc, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, hcii, one_mul]
      simp only [Fin.insertNth_apply_succAbove]
    simp only [hpt]
    rw [integral_fintype_prod_eq_prod (f := fun m q ↦ c (i.succAbove m) q p)]
    have hfac : ∀ m : Fin n, ∫ q, c (i.succAbove m) q p
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
          bivariateNormalLowerOrthant ρ p.1 (ρ * p.1 + σ * p.2) := fun m ↦ by
      rw [hc]
      exact hJ p (i.succAbove m)
    simp only [hfac, prod_const, card_univ, Fintype.card_fin]
  have hJm : Measurable fun p : ℝ × ℝ ↦ bivariateNormalLowerOrthant ρ p.1 (ρ * p.1 + σ * p.2) ^ n :=
    ((measurable_bivariateNormalLowerOrthant ρ).comp (measurable_fst.prodMk
      ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd)))).pow_const n
  rw [h1, h2, integral_prod _ (integrable_of_abs_le hJm fun p ↦ by
    rw [abs_of_nonneg (pow_nonneg (bivariateNormalLowerOrthant_nonneg _ _ _) n)]
    exact pow_le_one₀ (bivariateNormalLowerOrthant_nonneg _ _ _)
      (bivariateNormalLowerOrthant_le_one _ _ _))]

theorem sum_noiseStability_simplexCell {d n : ℕ} {ρ : ℝ} (hρ : ρ ^ 2 < 1)
    {v : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hv : IsRegularSimplex v) :
    ∑ i, noiseStability ρ (simplexCell v i) =
      (n + 1) * ∫ g, ∫ h, bivariateNormalLowerOrthant ρ g (ρ * g + √(1 - ρ ^ 2) * h) ^ n
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  have hk : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [sum_noiseStability_simplexCell_eq hk ρ hv,
    integral_stdGaussian_eq_integral_pi (measurable_sum_indicator_simplexCell _ ρ _)]
  have hm : ∀ i : Fin (n + 1), Measurable (Function.uncurry fun g h : Fin (n + 1) → ℝ ↦
      (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator
        (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (toLp 2 g) *
        (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator 1
          (ρ • toLp 2 g + √(1 - ρ ^ 2) • toLp 2 h)) := fun i ↦ by
    have hS := measurableSet_simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i
    exact ((measurable_one.indicator hS).comp ((measurable_toLp 2 _).comp measurable_fst)).mul
      ((measurable_one.indicator hS).comp (by fun_prop))
  have h1 : ∀ g : Fin (n + 1) → ℝ, ∫ h, ∑ i, (simplexCell (fun j ↦ EuclideanSpace.single j
      (1 : ℝ)) i).indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (toLp 2 g) *
        (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator 1
          (ρ • toLp 2 g + √(1 - ρ ^ 2) • toLp 2 h)
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
      ∑ i, ∫ h, (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator
        (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (toLp 2 g) *
        (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator 1
          (ρ • toLp 2 g + √(1 - ρ ^ 2) • toLp 2 h)
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) := fun g ↦
    integral_finsetSum _ fun i _ ↦ integrable_of_abs_le
      ((hm i).comp (measurable_const.prodMk measurable_id)) fun _ ↦
        abs_indicator_one_mul_le _ _ _ _
  simp only [h1]
  rw [integral_finsetSum _ fun i _ ↦ integrable_integral_of_abs_le (hm i)
    fun _ _ ↦ abs_indicator_one_mul_le _ _ _ _]
  simp only [integral_pi_indicator_simplexCell hρ, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

end B0124
