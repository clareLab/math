module

public import B0142.Limit.Model
public import B0142.Statements.Main

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Ω → Fin n} {X G : Ω → EuclideanSpace ℝ (Fin d)}

theorem measureReal_label_prod (hB : Measurable B) (hX : Measurable X) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) (s : Set (Fin n))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    P.real ((fun ω ↦ (B ω, (X + G) ω)) ⁻¹' (s ×ˢ A)) =
      ∫ y in A, likelihood P X ((B ⁻¹' s).indicator fun _ ↦ (1 : ℝ)) y
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hT : Measurable fun ω ↦ (B ω, X ω) := hB.prodMk hX
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  have hsA : MeasurableSet (s ×ˢ A) := hs.prod hA
  have hΦ : Measurable fun ω ↦ (B ω, (X + G) ω) := hB.prodMk (hX.add hG)
  have h := integral_comp_add_eq (T := fun ω ↦ (B ω, X ω)) (χ := Prod.snd) hT hG measurable_snd
    hGlaw hind (F := fun p : (Fin n × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      (s ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (p.1.1, p.2))
    ((measurable_const.indicator hsA).comp (measurable_fst.fst.prodMk measurable_snd)) (C := 1)
    (fun p ↦ by by_cases hp : (p.1.1, p.2) ∈ s ×ˢ A <;> simp [hp])
  have e1 : P.real ((fun ω ↦ (B ω, (X + G) ω)) ⁻¹' (s ×ˢ A)) =
      ∫ ω, (s ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (B ω, X ω + G ω) ∂P := by
    rw [← integral_indicator_one (hΦ hsA)]
    rfl
  rw [e1]
  refine h.trans ?_
  rw [← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
    unfold likelihood
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only
    by_cases hω : B ω ∈ s
    · rw [indicator_of_mem (show (B ω, y) ∈ s ×ˢ A from ⟨hω, hy⟩),
        indicator_of_mem (show ω ∈ B ⁻¹' s from hω)]
    · rw [indicator_of_notMem (show (B ω, y) ∉ s ×ˢ A from fun h ↦ hω h.1),
        indicator_of_notMem (show ω ∉ B ⁻¹' s from hω)]
  · rw [indicator_of_notMem hy]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
    simp only
    rw [indicator_of_notMem (show (B ω, y) ∉ s ×ˢ A from fun h ↦ hy h.2), zero_mul]
    rfl

theorem map_label_eq_withDensity (hB : Measurable B) (hX : Measurable X) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) (hpos : ∀ i, 0 < P.real (B ⁻¹' {i})) :
    P.map (fun ω ↦ (B ω, (X + G) ω)) =
      ((P.map B).prod (P.map (X + G))).withDensity fun p ↦ ENNReal.ofReal
        (likelihood P X ((B ⁻¹' {p.1}).indicator fun _ ↦ (1 : ℝ)) p.2 /
          (P.real (B ⁻¹' {p.1}) * marginalDensity P X p.2)) := by
  have hT : Measurable fun ω ↦ (B ω, X ω) := hB.prodMk hX
  have hΦ : Measurable fun ω ↦ (B ω, (X + G) ω) := hB.prodMk (hX.add hG)
  have hPY : P.map (X + G) = (stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity
      fun y ↦ ENNReal.ofReal (marginalDensity P X y) :=
    map_add_eq_withDensity (T := fun ω ↦ (B ω, X ω)) (χ := Prod.snd) hT hG measurable_snd
      hGlaw hind
  have hprop := label_likelihood_pos_logConvex hX hB hpos
  have hMm : ∀ i, Measurable (likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ))) :=
    fun i ↦ measurable_likelihood hX (measurable_const.indicator (hB (measurableSet_singleton i)))
  have hSm : Measurable (marginalDensity P X) := measurable_marginalDensity hX
  have hSpos : ∀ y, 0 < marginalDensity P X y := marginalDensity_pos hX
  have hfm : Measurable fun p : Fin n × EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal
      (likelihood P X ((B ⁻¹' {p.1}).indicator fun _ ↦ (1 : ℝ)) p.2 /
        (P.real (B ⁻¹' {p.1}) * marginalDensity P X p.2)) :=
    measurable_from_prod_countable_right fun i ↦ by
      dsimp only
      exact ((hMm i).div (measurable_const.mul hSm)).ennreal_ofReal
  have : IsProbabilityMeasure (P.map fun ω ↦ (B ω, (X + G) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hrect : ∀ (s : Set (Fin n)) (A : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet A →
      P.map (fun ω ↦ (B ω, (X + G) ω)) (s ×ˢ A) =
        ((P.map B).prod (P.map (X + G))).withDensity (fun p ↦ ENNReal.ofReal
          (likelihood P X ((B ⁻¹' {p.1}).indicator fun _ ↦ (1 : ℝ)) p.2 /
            (P.real (B ⁻¹' {p.1}) * marginalDensity P X p.2))) (s ×ˢ A) := by
    intro s A hA
    classical
    have hs : MeasurableSet s := MeasurableSet.of_discrete
    set F : Finset (Fin n) := Finset.univ.filter (· ∈ s) with hF
    have hFs : ((F : Set (Fin n))) = s := by
      ext i
      simp [hF]
    have hL : ∀ y, likelihood P X ((B ⁻¹' s).indicator fun _ ↦ (1 : ℝ)) y =
        ∑ i ∈ F, likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y := fun y ↦ by
      rw [sum_likelihood_label hX hB F y, hFs]
    rw [Measure.map_apply hΦ (hs.prod hA), ← ofReal_measureReal,
      measureReal_label_prod hB hX hG hGlaw hind s hA, withDensity_apply _ (hs.prod hA),
      ← Measure.prod_restrict, lintegral_prod _ hfm.aemeasurable, lintegral_fintype]
    simp_rw [hL]
    rw [integral_finsetSum _ fun i _ ↦ (hprop.2.2.2.1 i).integrableOn,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ setIntegral_nonneg hA fun y _ ↦ (hprop.1 y i).le]
    have hgi : ∀ i, Measurable fun y ↦ ENNReal.ofReal
        (likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y /
          (P.real (B ⁻¹' {i}) * marginalDensity P X y)) := fun i ↦
      ((hMm i).div (measurable_const.mul hSm)).ennreal_ofReal
    have hSo : Measurable fun y ↦ ENNReal.ofReal (marginalDensity P X y) := hSm.ennreal_ofReal
    have hi : ∀ i, (∫⁻ y, ENNReal.ofReal
        (likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y /
          (P.real (B ⁻¹' {i}) * marginalDensity P X y)) ∂(P.map (X + G)).restrict A) *
        ((P.map B).restrict s) {i} = if i ∈ s then ENNReal.ofReal (∫ y in A,
          likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y
            ∂stdGaussian (EuclideanSpace ℝ (Fin d))) else 0 := by
      intro i
      rw [Measure.restrict_apply (measurableSet_singleton i)]
      split_ifs with his
      · rw [singleton_inter_of_mem his, Measure.map_apply hB (measurableSet_singleton i),
          ← ofReal_measureReal, hPY, restrict_withDensity hA,
          lintegral_withDensity_eq_lintegral_mul _ hSo (hgi i),
          ofReal_integral_eq_lintegral_ofReal (hprop.2.2.2.1 i).integrableOn
            (ae_of_all _ fun y ↦ (hprop.1 y i).le), ← lintegral_mul_const _ (hSo.mul (hgi i))]
        refine lintegral_congr fun y ↦ ?_
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (hSpos y).le, ← ENNReal.ofReal_mul
          (mul_nonneg (hSpos y).le (div_nonneg (hprop.1 y i).le
            (mul_nonneg (hpos i).le (hSpos y).le)))]
        congr 1
        have h1 := (hSpos y).ne'
        have h2 := (hpos i).ne'
        field_simp
      · rw [singleton_inter_of_notMem his, measure_empty, mul_zero]
    simp_rw [hi]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨s, -, A, hA, rfl⟩
    exact hrect s A hA
  · rw [← univ_prod_univ]
    exact hrect univ univ MeasurableSet.univ

theorem mutualInformation_label_eq (hB : Measurable B) (hX : Measurable X) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) (hpos : ∀ i, 0 < P.real (B ⁻¹' {i})) :
    mutualInformation P B (X + G) = ∑ i, ∫⁻ y, ENNReal.ofReal (P.real (B ⁻¹' {i}) *
      marginalDensity P X y * klFun (likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y /
        (P.real (B ⁻¹' {i}) * marginalDensity P X y))) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hT : Measurable fun ω ↦ (B ω, X ω) := hB.prodMk hX
  have hΦ : Measurable fun ω ↦ (B ω, (X + G) ω) := hB.prodMk (hX.add hG)
  have hPY : P.map (X + G) = (stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity
      fun y ↦ ENNReal.ofReal (marginalDensity P X y) :=
    map_add_eq_withDensity (T := fun ω ↦ (B ω, X ω)) (χ := Prod.snd) hT hG measurable_snd
      hGlaw hind
  have hprop := label_likelihood_pos_logConvex hX hB hpos
  have hMm : ∀ i, Measurable (likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ))) :=
    fun i ↦ measurable_likelihood hX (measurable_const.indicator (hB (measurableSet_singleton i)))
  have hSm : Measurable (marginalDensity P X) := measurable_marginalDensity hX
  have hSpos : ∀ y, 0 < marginalDensity P X y := marginalDensity_pos hX
  have hfm : Measurable fun p : Fin n × EuclideanSpace ℝ (Fin d) ↦
      likelihood P X ((B ⁻¹' {p.1}).indicator fun _ ↦ (1 : ℝ)) p.2 /
        (P.real (B ⁻¹' {p.1}) * marginalDensity P X p.2) :=
    measurable_from_prod_countable_right fun i ↦ by
      dsimp only
      exact (hMm i).div (measurable_const.mul hSm)
  have hf0 : ∀ p : Fin n × EuclideanSpace ℝ (Fin d), 0 ≤
      likelihood P X ((B ⁻¹' {p.1}).indicator fun _ ↦ (1 : ℝ)) p.2 /
        (P.real (B ⁻¹' {p.1}) * marginalDensity P X p.2) := fun p ↦
    div_nonneg (hprop.1 p.2 p.1).le (mul_nonneg (hpos p.1).le (hSpos p.2).le)
  have hmap := map_label_eq_withDensity hB hX hG hGlaw hind hpos
  have : IsFiniteMeasure (((P.map B).prod (P.map (X + G))).withDensity fun p ↦ ENNReal.ofReal
      (likelihood P X ((B ⁻¹' {p.1}).indicator fun _ ↦ (1 : ℝ)) p.2 /
        (P.real (B ⁻¹' {p.1}) * marginalDensity P X p.2))) := by
    rw [← hmap]
    exact Measure.isFiniteMeasure_map _ _
  have hkm : Measurable fun p : Fin n × EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (klFun
      (likelihood P X ((B ⁻¹' {p.1}).indicator fun _ ↦ (1 : ℝ)) p.2 /
        (P.real (B ⁻¹' {p.1}) * marginalDensity P X p.2))) :=
    (measurable_klFun.comp hfm).ennreal_ofReal
  have hki : ∀ i, Measurable fun y ↦ ENNReal.ofReal (klFun
      (likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y /
        (P.real (B ⁻¹' {i}) * marginalDensity P X y))) := fun i ↦
    (measurable_klFun.comp ((hMm i).div (measurable_const.mul hSm))).ennreal_ofReal
  have hSo : Measurable fun y ↦ ENNReal.ofReal (marginalDensity P X y) := hSm.ennreal_ofReal
  unfold mutualInformation
  rw [hmap, klDiv_withDensity_left hfm hf0, lintegral_prod _ hkm.aemeasurable,
    lintegral_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Measure.map_apply hB (measurableSet_singleton i), ← ofReal_measureReal, hPY,
    lintegral_withDensity_eq_lintegral_mul _ hSo (hki i), ← lintegral_mul_const _ (hSo.mul (hki i))]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hSpos y).le, ← ENNReal.ofReal_mul
    (mul_nonneg (hSpos y).le (klFun_nonneg (hf0 (i, y))))]
  congr 1
  ring

end B0142
