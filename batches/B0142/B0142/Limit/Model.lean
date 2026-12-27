module

public import B0142.Model.Density
public import B0142.Model.Entropy
public import B0142.Model.LogConvex

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal

variable {d n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem klDiv_map_add_eq {T : Ω → α} {G : Ω → EuclideanSpace ℝ (Fin d)}
    {χ : α → EuclideanSpace ℝ (Fin d)} (hT : Measurable T) (hG : Measurable G)
    (hχ : Measurable χ) (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G T P) :
    klDiv (P.map fun ω ↦ χ (T ω) + G ω) (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ y, ENNReal.ofReal (klFun (marginalDensity P (fun ω ↦ χ (T ω)) y))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
    klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map fun ω ↦ χ (T ω) + G ω) =
      ∫⁻ y, ENNReal.ofReal (marginalDensity P (fun ω ↦ χ (T ω)) y - 1 -
        log (marginalDensity P (fun ω ↦ χ (T ω)) y)) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hX : Measurable fun ω ↦ χ (T ω) := hχ.comp hT
  have hmap := map_add_eq_withDensity hT hG hχ hGlaw hind
  set S := marginalDensity P (fun ω ↦ χ (T ω))
  have hmap' : P.map (fun ω ↦ χ (T ω) + G ω) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity fun y ↦ ENNReal.ofReal (S y) := hmap
  have hSm : Measurable S := measurable_marginalDensity hX
  have hSpos : ∀ y, 0 < S y := marginalDensity_pos hX
  have : IsFiniteMeasure ((stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity
      fun y ↦ ENNReal.ofReal (S y)) :=
    isFiniteMeasure_withDensity_ofReal (integrable_marginalDensity hX).hasFiniteIntegral
  rw [hmap', klDiv_withDensity_left hSm fun y ↦ (hSpos y).le,
    klDiv_withDensity_right hSm hSpos]
  exact ⟨rfl, rfl⟩

theorem integrable_of_lintegral_eq {β : Type*} [MeasurableSpace β] {μ : Measure β} {f : β → ℝ}
    (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) {J : ℝ} (hJ0 : 0 ≤ J)
    (h : ∫⁻ y, ENNReal.ofReal (f y) ∂μ = ENNReal.ofReal J) :
    Integrable f μ ∧ ∫ y, f y ∂μ = J := by
  have hI : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0), h]
    exact ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable, h,
    ENNReal.toReal_ofReal hJ0]

theorem integrable_of_lintegral_le {β : Type*} [MeasurableSpace β] {μ : Measure β} {f : β → ℝ}
    (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) {J : ℝ} (hJ0 : 0 ≤ J)
    (h : ∫⁻ y, ENNReal.ofReal (f y) ∂μ ≤ ENNReal.ofReal J) :
    Integrable f μ ∧ ∫ y, f y ∂μ ≤ J := by
  have hI : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hJ0, ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hf0)]
  exact h

variable {X : Ω → EuclideanSpace ℝ (Fin d)} {B : Ω → Fin n}

theorem sum_likelihood_label (hX : Measurable X) (hB : Measurable B) (A : Finset (Fin n))
    (y : EuclideanSpace ℝ (Fin d)) :
    ∑ i ∈ A, likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y =
      likelihood P X ((B ⁻¹' (A : Set (Fin n))).indicator fun _ ↦ (1 : ℝ)) y := by
  have hb : ∀ (E : Set Ω), ∀ ω, |E.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := fun E ω ↦ by
    by_cases h : ω ∈ E <;> simp [h]
  unfold likelihood
  rw [← integral_finsetSum _ fun i _ ↦ integrable_mul_likelihoodRatio
    ((measurable_const.indicator (hB (measurableSet_singleton i))).aestronglyMeasurable)
    (hb _) hX y]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only
  rw [← Finset.sum_mul]
  congr 1
  by_cases h : B ω ∈ A
  · rw [indicator_of_mem (show ω ∈ B ⁻¹' (A : Set (Fin n)) from h),
      Finset.sum_eq_single_of_mem (B ω) h fun j _ hj ↦ indicator_of_notMem
        (show ω ∉ B ⁻¹' {j} from fun h' ↦ hj h'.symm) _]
    exact indicator_of_mem (show ω ∈ B ⁻¹' {B ω} from rfl) _
  · rw [indicator_of_notMem (show ω ∉ B ⁻¹' (A : Set (Fin n)) from h)]
    refine Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem ?_ _
    intro h'
    exact h (h' ▸ hj)

theorem sum_likelihood_label_univ (hX : Measurable X) (hB : Measurable B)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∑ i, likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y = marginalDensity P X y := by
  rw [sum_likelihood_label hX hB Finset.univ y, Finset.coe_univ, preimage_univ]
  unfold likelihood marginalDensity
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp

theorem label_likelihood_pos_logConvex (hX : Measurable X) (hB : Measurable B)
    (hpos : ∀ i, 0 < P.real (B ⁻¹' {i})) :
    (∀ y i, 0 < likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y) ∧
    (∀ i, Continuous fun y ↦ likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y) ∧
    (∀ A : Finset (Fin n), A.Nonempty → ConvexOn ℝ univ fun y ↦
      log (∑ i ∈ A, likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y)) ∧
    (∀ i, Integrable (fun y ↦ likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ i, ∫ y, likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = P.real (B ⁻¹' {i})) := by
  have hb : ∀ (E : Set Ω), ∀ ω, |E.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := fun E ω ↦ by
    by_cases h : ω ∈ E <;> simp [h]
  have hn : ∀ (E : Set Ω), ∀ ω, 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) ω := fun E ω ↦ by
    by_cases h : ω ∈ E <;> simp [h]
  have hm : ∀ (E : Set Ω), MeasurableSet E →
      Measurable (E.indicator fun _ ↦ (1 : ℝ)) := fun E hE ↦ measurable_const.indicator hE
  have hint1 : ∀ (E : Set Ω), MeasurableSet E →
      ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real E := fun E hE ↦ by
    rw [integral_indicator_const _ hE, smul_eq_mul, mul_one]
  have hEpos : ∀ A : Finset (Fin n), A.Nonempty →
      0 < ∫ ω, (B ⁻¹' (A : Set (Fin n))).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    intro A hA
    obtain ⟨i, hi⟩ := hA
    rw [hint1 _ (hB (Finset.measurableSet A))]
    exact (hpos i).trans_le (measureReal_mono (preimage_mono (by simpa using hi)))
  have hsing : ∀ i, 0 < ∫ ω, (B ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := fun i ↦ by
    rw [hint1 _ (hB (measurableSet_singleton i))]
    exact hpos i
  refine ⟨fun y i ↦ likelihood_pos hX (hm _ (hB (measurableSet_singleton i))) (hb _) (hn _)
      (hsing i) y, fun i ↦ continuous_likelihood hX (hm _ (hB (measurableSet_singleton i)))
      (hb _), fun A hA ↦ ?_, fun i ↦ integrable_likelihood hX
      (hm _ (hB (measurableSet_singleton i))) (hb _), fun i ↦ ?_⟩
  · simp_rw [sum_likelihood_label hX hB A]
    exact convexOn_log_likelihood hX (hm _ (hB (Finset.measurableSet A))) (hb _) (hn _)
      fun y ↦ likelihood_pos hX (hm _ (hB (Finset.measurableSet A))) (hb _) (hn _) (hEpos A hA) y
  · rw [integral_likelihood hX (hm _ (hB (measurableSet_singleton i))) (hb _),
      hint1 _ (hB (measurableSet_singleton i))]

end B0142
