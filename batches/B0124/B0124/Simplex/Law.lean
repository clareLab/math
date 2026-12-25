module

public import B0124.Gaussian.BivariateNormal

@[expose] public section

namespace B0124

open B0070 (ornsteinUhlenbeck noiseStability halfSpace)

open MeasureTheory ProbabilityTheory Real Set Filter Topology Finset WithLp Complex
open scoped RealInnerProductSpace

theorem noiseStability_eq_integral {d : ℕ} (ρ : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    noiseStability ρ A = ∫ x, ∫ y, A.indicator 1 x * A.indicator 1 (ρ • x + √(1 - ρ ^ 2) • y)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  unfold noiseStability ornsteinUhlenbeck
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (integral_const_mul _ _).symm

theorem measurableSet_simplexCell {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k) :
    MeasurableSet (simplexCell v i) := by
  have : simplexCell v i =
      ⋂ j, ({x | ⟪v j, x⟫ ≤ ⟪v i, x⟫} ∩ {x | j < i → ⟪v j, x⟫ < ⟪v i, x⟫}) := by
    ext x
    simp [simplexCell]
  rw [this]
  refine MeasurableSet.iInter fun j ↦ (measurableSet_le (by fun_prop) (by fun_prop)).inter ?_
  by_cases hji : j < i
  · simpa [hji] using measurableSet_lt (f := fun x ↦ ⟪v j, x⟫) (g := fun x ↦ ⟪v i, x⟫)
      (by fun_prop) (by fun_prop)
  · simp [hji]

theorem inner_single_toLp {k : ℕ} (j : Fin k) (f : Fin k → ℝ) :
    ⟪EuclideanSpace.single j (1 : ℝ), (toLp 2 f : EuclideanSpace ℝ (Fin k))⟫ = f j := by
  rw [EuclideanSpace.inner_single_left]
  simp

theorem mem_simplexCell_single_iff {k : ℕ} (i : Fin k) (f : Fin k → ℝ) :
    (toLp 2 f : EuclideanSpace ℝ (Fin k)) ∈
        simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i ↔
      ∀ j, f j ≤ f i ∧ (j < i → f j < f i) := by
  simp only [simplexCell, Set.mem_ofPred_eq, inner_single_toLp]

theorem mem_simplexCell_iff_single {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ simplexCell v i ↔ (toLp 2 (fun j ↦ ⟪v j, x⟫) : EuclideanSpace ℝ (Fin k)) ∈
      simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i := by
  rw [mem_simplexCell_single_iff]
  rfl

theorem mem_simplexCell_sub_iff {k : ℕ} (i : Fin k) (f : Fin k → ℝ) (c : ℝ) :
    (toLp 2 (fun j ↦ f j - c) : EuclideanSpace ℝ (Fin k)) ∈
        simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i ↔
      (toLp 2 f : EuclideanSpace ℝ (Fin k)) ∈
        simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i := by
  rw [mem_simplexCell_single_iff, mem_simplexCell_single_iff]
  refine forall_congr' fun j ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, fun h ↦ by linarith [h2 h]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, fun h ↦ by linarith [h2 h]⟩

theorem inner_toLp_inner_eq {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin k)) :
    ⟪(toLp 2 (fun j ↦ ⟪v j, x⟫) : EuclideanSpace ℝ (Fin k)), t⟫ = ⟪x, ∑ j, t j • v j⟫ := by
  rw [PiLp.inner_apply, inner_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, PiLp.toLp_apply, Real.inner_apply, real_inner_comm, mul_comm]

theorem norm_sq_sum_smul_of_isRegularSimplex {d k : ℕ} {v : Fin k → EuclideanSpace ℝ (Fin d)}
    (hv : IsRegularSimplex v) (t : EuclideanSpace ℝ (Fin k)) :
    ‖∑ j, t j • v j‖ ^ 2 = ∑ j, t j ^ 2 - (∑ j, t j) ^ 2 / k := by
  have hv' : ∀ i j, ⟪v i, v j⟫ = (if i = j then 1 else 0) - 1 / (k : ℝ) := hv
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have h2 : ∑ i, ∑ j, t i * t j / (k : ℝ) = (∑ j, t j) ^ 2 / k := by
    rw [sq, sum_mul_sum, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_div]
  calc ∑ i, ⟪t i • v i, ∑ j, t j • v j⟫ =
        ∑ i, ∑ j, ((if i = j then t i * t j else 0) - t i * t j / k) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right, hv']
        split_ifs <;> ring
    _ = ∑ j, t j ^ 2 - (∑ j, t j) ^ 2 / k := by
        simp only [sum_sub_distrib, sum_ite_eq, Finset.mem_univ, ite_true, h2]
        congr 1
        exact sum_congr rfl fun i _ ↦ by ring

theorem norm_sq_sub_mean (k : ℕ) (hk : (k : ℝ) ≠ 0) (t : EuclideanSpace ℝ (Fin k)) :
    ‖(toLp 2 (fun j ↦ t j - (∑ l, t l) / k) : EuclideanSpace ℝ (Fin k))‖ ^ 2 =
      ∑ j, t j ^ 2 - (∑ j, t j) ^ 2 / k := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Real.inner_apply]
  have e : ∀ j : Fin k, (t j - (∑ l, t l) / k) * (t j - (∑ l, t l) / k) =
      t j ^ 2 - 2 * t j * ((∑ l, t l) / k) + ((∑ l, t l) / k) ^ 2 := fun j ↦ by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← sum_mul, ← mul_sum]
  field_simp
  ring

theorem inner_sub_mean_eq (k : ℕ) (g t : EuclideanSpace ℝ (Fin k)) :
    ⟪(toLp 2 (fun j ↦ g j - (∑ l, g l) / k) : EuclideanSpace ℝ (Fin k)), t⟫ =
      ⟪g, (toLp 2 (fun j ↦ t j - (∑ l, t l) / k) : EuclideanSpace ℝ (Fin k))⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Real.inner_apply, sub_mul, mul_sub, sum_sub_distrib]
  rw [← sum_mul, ← mul_sum]
  ring

theorem map_inner_stdGaussian_isRegularSimplex {d k : ℕ} (hk : (k : ℝ) ≠ 0)
    {v : Fin k → EuclideanSpace ℝ (Fin d)} (hv : IsRegularSimplex v) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun x ↦ (toLp 2 (fun j ↦ ⟪v j, x⟫) : EuclideanSpace ℝ (Fin k))) =
      (stdGaussian (EuclideanSpace ℝ (Fin k))).map
        (fun g ↦ (toLp 2 (fun j ↦ g j - (∑ l, g l) / k) : EuclideanSpace ℝ (Fin k))) := by
  have hV : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      (toLp 2 (fun j ↦ ⟪v j, x⟫) : EuclideanSpace ℝ (Fin k)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_const.inner continuous_id)
  have hP : Continuous fun g : EuclideanSpace ℝ (Fin k) ↦
      (toLp 2 (fun j ↦ g j - (∑ l, g l) / k) : EuclideanSpace ℝ (Fin k)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    exact ((PiLp.continuous_apply 2 _ j).sub ((continuous_finsetSum _ fun l _ ↦
      PiLp.continuous_apply 2 _ l).div_const _))
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, charFun_apply, integral_map hV.measurable.aemeasurable (by fun_prop),
    integral_map hP.measurable.aemeasurable (by fun_prop)]
  simp only [inner_toLp_inner_eq, inner_sub_mean_eq]
  have hn : ‖∑ j, t j • v j‖ =
      ‖(toLp 2 (fun j ↦ t j - (∑ l, t l) / k) : EuclideanSpace ℝ (Fin k))‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_sum_smul_of_isRegularSimplex hv,
      norm_sq_sub_mean k hk]
  rw [← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, hn]

theorem integral_integral_comp_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} (hf : Measurable f) {G : β → β → ℝ}
    (hG : Measurable (Function.uncurry G)) :
    ∫ x, ∫ y, G (f x) (f y) ∂μ ∂μ = ∫ p, ∫ q, G p q ∂μ.map f ∂μ.map f := by
  have h1 : ∀ x, ∫ y, G (f x) (f y) ∂μ = ∫ q, G (f x) q ∂μ.map f := fun x ↦ by
    have hm : Measurable fun q ↦ G (f x) q := hG.comp (measurable_const.prodMk measurable_id)
    exact (integral_map hf.aemeasurable (f := fun q ↦ G (f x) q) hm.aestronglyMeasurable).symm
  simp only [h1]
  have hm : StronglyMeasurable fun p ↦ ∫ q, G p q ∂μ.map f :=
    StronglyMeasurable.integral_prod_right (f := G) hG.stronglyMeasurable
  exact (integral_map hf.aemeasurable (f := fun p ↦ ∫ q, G p q ∂μ.map f)
    hm.aestronglyMeasurable).symm

theorem indicator_one_eq_of_iff {α β : Type*} {A : Set α} {B : Set β} {x : α} {y : β}
    (h : x ∈ A ↔ y ∈ B) : A.indicator (1 : α → ℝ) x = B.indicator (1 : β → ℝ) y := by
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.1 hx)]
    rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hy ↦ hx (h.2 hy)]

theorem abs_indicator_one_mul_le {α β : Type*} (A : Set α) (B : Set β) (x : α) (y : β) :
    |A.indicator (1 : α → ℝ) x * B.indicator (1 : β → ℝ) y| ≤ 1 := by
  rw [abs_mul]
  calc |A.indicator (1 : α → ℝ) x| * |B.indicator (1 : β → ℝ) y| ≤ 1 * 1 :=
        mul_le_mul (abs_indicator_one_le A x) (abs_indicator_one_le B y) (abs_nonneg _)
          zero_le_one
    _ = 1 := one_mul 1

theorem integrable_integral_of_abs_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {F : α → β → ℝ} (hF : Measurable (Function.uncurry F)) {C : ℝ} (hC : ∀ x y, |F x y| ≤ C) :
    Integrable (fun x ↦ ∫ y, F x y ∂ν) μ :=
  (integrable_const C).mono'
    (StronglyMeasurable.integral_prod_right hF.stronglyMeasurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      have h := norm_integral_le_of_norm_le_const (μ := ν) (C := C)
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC x y)
      simpa using h)

theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F : α → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) : Integrable F μ :=
  (integrable_const C).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

theorem measurable_sum_indicator_simplexCell (k : ℕ) (ρ σ : ℝ) :
    Measurable (Function.uncurry fun p q : EuclideanSpace ℝ (Fin k) ↦
      ∑ i, (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator
        (1 : EuclideanSpace ℝ (Fin k) → ℝ) p *
        (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator 1
          (ρ • p + σ • q)) := by
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hS := measurableSet_simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i
  exact ((measurable_one.indicator hS).comp measurable_fst).mul
    ((measurable_one.indicator hS).comp (by fun_prop))

theorem sum_noiseStability_simplexCell_eq {d k : ℕ} (hk : (k : ℝ) ≠ 0) (ρ : ℝ)
    {v : Fin k → EuclideanSpace ℝ (Fin d)} (hv : IsRegularSimplex v) :
    ∑ i, noiseStability ρ (simplexCell v i) =
      ∫ g, ∫ h, ∑ i, (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator
        (1 : EuclideanSpace ℝ (Fin k) → ℝ) g *
        (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator 1
          (ρ • g + √(1 - ρ ^ 2) • h)
        ∂stdGaussian (EuclideanSpace ℝ (Fin k)) ∂stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = √(1 - ρ ^ 2) := ⟨_, rfl⟩
  rw [← hσ]
  obtain ⟨G, hG⟩ : ∃ G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ,
      G = fun p q ↦ ∑ i, (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator
        (1 : EuclideanSpace ℝ (Fin k) → ℝ) p *
        (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator 1 (ρ • p + σ • q) :=
    ⟨_, rfl⟩
  have hGm : Measurable (Function.uncurry G) := by
    rw [hG]
    exact measurable_sum_indicator_simplexCell k ρ σ
  have hVc : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      (toLp 2 (fun j ↦ ⟪v j, x⟫) : EuclideanSpace ℝ (Fin k)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_const.inner continuous_id)
  have hPc : Continuous fun g : EuclideanSpace ℝ (Fin k) ↦
      (toLp 2 (fun j ↦ g j - (∑ l, g l) / k) : EuclideanSpace ℝ (Fin k)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    exact ((PiLp.continuous_apply 2 _ j).sub ((continuous_finsetSum _ fun l _ ↦
      PiLp.continuous_apply 2 _ l).div_const _))
  have hGV : ∀ x y : EuclideanSpace ℝ (Fin d), ∑ i, (simplexCell v i).indicator 1 x *
      (simplexCell v i).indicator 1 (ρ • x + σ • y) =
        G (toLp 2 (fun j ↦ ⟪v j, x⟫)) (toLp 2 (fun j ↦ ⟪v j, y⟫)) := by
    intro x y
    rw [hG]
    refine sum_congr rfl fun i _ ↦ ?_
    congr 1
    · exact indicator_one_eq_of_iff (mem_simplexCell_iff_single v i x)
    · refine indicator_one_eq_of_iff ((mem_simplexCell_iff_single v i _).trans ?_)
      have e : (toLp 2 (fun j ↦ ⟪v j, ρ • x + σ • y⟫) : EuclideanSpace ℝ (Fin k)) =
          ρ • toLp 2 (fun j ↦ ⟪v j, x⟫) + σ • toLp 2 (fun j ↦ ⟪v j, y⟫) := by
        ext j
        simp [inner_add_right, inner_smul_right]
      rw [e]
  have hGP : ∀ g h : EuclideanSpace ℝ (Fin k),
      G (toLp 2 (fun j ↦ g j - (∑ l, g l) / k)) (toLp 2 (fun j ↦ h j - (∑ l, h l) / k)) =
        G g h := by
    intro g h
    rw [hG]
    refine sum_congr rfl fun i _ ↦ ?_
    congr 1
    · refine indicator_one_eq_of_iff ((mem_simplexCell_sub_iff i g _).trans ?_)
      rw [toLp_ofLp]
    · refine indicator_one_eq_of_iff ?_
      have e1 : ρ • (toLp 2 (fun j ↦ g j - (∑ l, g l) / k) : EuclideanSpace ℝ (Fin k)) +
          σ • toLp 2 (fun j ↦ h j - (∑ l, h l) / k) =
            toLp 2 (fun j ↦ (ρ * g j + σ * h j) - (ρ * ((∑ l, g l) / k) +
              σ * ((∑ l, h l) / k))) := by
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have e2 : (toLp 2 (fun j ↦ ρ * g j + σ * h j) : EuclideanSpace ℝ (Fin k)) =
          ρ • g + σ • h := by
        ext j
        simp
      rw [e1, mem_simplexCell_sub_iff, e2]
  have hF : ∀ i, Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
      (simplexCell v i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (simplexCell v i).indicator 1 (ρ • x + σ • y)) := fun i ↦ by
    have hS := measurableSet_simplexCell v i
    exact ((measurable_one.indicator hS).comp measurable_fst).mul
      ((measurable_one.indicator hS).comp (by fun_prop))
  calc ∑ i, noiseStability ρ (simplexCell v i) =
        ∑ i, ∫ x, ∫ y, (simplexCell v i).indicator 1 x *
          (simplexCell v i).indicator 1 (ρ • x + σ • y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        simp only [noiseStability_eq_integral, hσ]
    _ = ∫ x, ∑ i, ∫ y, (simplexCell v i).indicator 1 x *
          (simplexCell v i).indicator 1 (ρ • x + σ • y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
        (integral_finsetSum _ fun i _ ↦ integrable_integral_of_abs_le (hF i)
          fun x y ↦ abs_indicator_one_mul_le _ _ x _).symm
    _ = ∫ x, ∫ y, ∑ i, (simplexCell v i).indicator 1 x *
          (simplexCell v i).indicator 1 (ρ • x + σ • y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        refine (integral_finsetSum _ fun i _ ↦ integrable_of_abs_le
          ((hF i).comp (measurable_const.prodMk measurable_id))
          fun y ↦ abs_indicator_one_mul_le _ _ x _).symm
    _ = ∫ x, ∫ y, G (toLp 2 (fun j ↦ ⟪v j, x⟫)) (toLp 2 (fun j ↦ ⟪v j, y⟫))
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        simp only [hGV]
    _ = ∫ p, ∫ q, G p q ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).map
          (fun x ↦ (toLp 2 (fun j ↦ ⟪v j, x⟫) : EuclideanSpace ℝ (Fin k)))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).map
          (fun x ↦ (toLp 2 (fun j ↦ ⟪v j, x⟫) : EuclideanSpace ℝ (Fin k))) :=
        integral_integral_comp_map hVc.measurable hGm
    _ = ∫ p, ∫ q, G p q ∂(stdGaussian (EuclideanSpace ℝ (Fin k))).map
          (fun g ↦ (toLp 2 (fun j ↦ g j - (∑ l, g l) / k) : EuclideanSpace ℝ (Fin k)))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin k))).map
          (fun g ↦ (toLp 2 (fun j ↦ g j - (∑ l, g l) / k) : EuclideanSpace ℝ (Fin k))) := by
        rw [map_inner_stdGaussian_isRegularSimplex hk hv]
    _ = ∫ g, ∫ h, G (toLp 2 (fun j ↦ g j - (∑ l, g l) / k))
          (toLp 2 (fun j ↦ h j - (∑ l, h l) / k))
          ∂stdGaussian (EuclideanSpace ℝ (Fin k)) ∂stdGaussian (EuclideanSpace ℝ (Fin k)) :=
        (integral_integral_comp_map hPc.measurable hGm).symm
    _ = _ := by
        simp only [hGP]
        rw [hG]

theorem integral_stdGaussian_eq_integral_pi {k : ℕ}
    {F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    ∫ g, ∫ h, F g h ∂stdGaussian (EuclideanSpace ℝ (Fin k))
        ∂stdGaussian (EuclideanSpace ℝ (Fin k)) =
      ∫ g, ∫ h, F (toLp 2 g) (toLp 2 h) ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)
        ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) := by
  have h1 : ∀ g, ∫ h, F g h ∂stdGaussian (EuclideanSpace ℝ (Fin k)) =
      ∫ h, F g (toLp 2 h) ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) := fun g ↦
    (integral_pi_toLp (f := fun h ↦ F g h)
      (hF.comp (measurable_const.prodMk measurable_id))).symm
  simp only [h1]
  have hm : Measurable fun g : EuclideanSpace ℝ (Fin k) ↦
      ∫ h, F g (toLp 2 h) ∂Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) :=
    (StronglyMeasurable.integral_prod_right (f := fun g (h : Fin k → ℝ) ↦ F g (toLp 2 h))
      (hF.comp (measurable_fst.prodMk ((measurable_toLp 2 _).comp
        measurable_snd))).stronglyMeasurable).measurable
  exact (integral_pi_toLp hm).symm

theorem indicator_simplexCell_eq_prod {k : ℕ} (i : Fin k) (f : Fin k → ℝ) :
    (simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i).indicator
        (1 : EuclideanSpace ℝ (Fin k) → ℝ) (toLp 2 f) =
      ∏ j, (if j < i then (Iio (f i)).indicator (1 : ℝ → ℝ) (f j)
        else (Iic (f i)).indicator (1 : ℝ → ℝ) (f j)) := by
  by_cases h : (toLp 2 f : EuclideanSpace ℝ (Fin k)) ∈
      simplexCell (fun j ↦ EuclideanSpace.single j (1 : ℝ)) i
  · rw [Set.indicator_of_mem h]
    have h' := (mem_simplexCell_single_iff i f).1 h
    refine (prod_eq_one fun j _ ↦ ?_).symm
    split_ifs with hji
    · exact Set.indicator_of_mem ((h' j).2 hji) (1 : ℝ → ℝ)
    · exact Set.indicator_of_mem (h' j).1 (1 : ℝ → ℝ)
  · rw [Set.indicator_of_notMem h]
    have h' : ¬ ∀ j, f j ≤ f i ∧ (j < i → f j < f i) := fun hh ↦
      h ((mem_simplexCell_single_iff i f).2 hh)
    obtain ⟨j, hj⟩ := not_forall.1 h'
    refine (prod_eq_zero (mem_univ j) ?_).symm
    split_ifs with hji
    · refine Set.indicator_of_notMem (fun hm ↦ hj ⟨(show f j < f i from hm).le,
        fun _ ↦ hm⟩) _
    · refine Set.indicator_of_notMem (fun hm ↦ hj ⟨hm, fun h2 ↦ absurd h2 hji⟩) _

end B0124
