module

public import B0142.Limit.Model
public import B0142.Model.Posterior
public import B0142.Statements.Main

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem condExp_label_eq {B : Ω → Fin n} {X G : Ω → EuclideanSpace ℝ (Fin d)} (hB : Measurable B)
    (hX : Measurable X) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) (i : Fin n) :
    P[(B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ) | MeasurableSpace.comap (X + G) inferInstance] =ᵐ[P]
      fun ω ↦ likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) (X ω + G ω) /
        marginalDensity P X (X ω + G ω) := by
  have hT : Measurable fun ω ↦ (B ω, X ω) := hB.prodMk hX
  set u : Fin n × EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ if t.1 = i then 1 else 0 with hu
  have hum : Measurable u := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurable_fst (measurableSet_singleton i)
  have huC : ∀ t, |u t| ≤ 1 := fun t ↦ by
    simp only [hu]
    split_ifs <;> simp
  have hind' : (fun ω ↦ u (B ω, X ω)) = (B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ) := by
    funext ω
    by_cases h : B ω = i
    · simp [hu, h]
    · simp [hu, h]
  have h := condExp_eq_likelihood_div (T := fun ω ↦ (B ω, X ω)) (χ := Prod.snd) hT hG
    measurable_snd hGlaw hind hum huC
  simp only at h
  rw [hind'] at h
  exact h

theorem varianceCondExp_label_eq {B : Ω → Fin n} {X G : Ω → EuclideanSpace ℝ (Fin d)}
    (hB : Measurable B) (hX : Measurable X) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) (w : Fin n → H) :
    varianceCondExp P (fun ω ↦ w (B ω)) (X + G) =
      ∑ i, ∑ j, ⟪w i, w j⟫ * ∫ y, (likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y -
        P.real (B ⁻¹' {i}) * marginalDensity P X y) *
        (likelihood P X ((B ⁻¹' {j}).indicator fun _ ↦ (1 : ℝ)) y -
          P.real (B ⁻¹' {j}) * marginalDensity P X y) / marginalDensity P X y
            ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  set ind : Fin n → Ω → ℝ := fun i ↦ (B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ) with hinddef
  set S := marginalDensity P X with hS
  set p : Fin n → ℝ := fun i ↦ P.real (B ⁻¹' {i}) with hp
  set q : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i y ↦ likelihood P X (ind i) y / S y
    with hq
  have hT : Measurable fun ω ↦ (B ω, X ω) := hB.prodMk hX
  have hb : ∀ i ω, |ind i ω| ≤ 1 := fun i ω ↦ by
    by_cases h : ω ∈ B ⁻¹' {i} <;> simp [hinddef, h]
  have hn0 : ∀ i ω, 0 ≤ ind i ω := fun i ω ↦ by
    by_cases h : ω ∈ B ⁻¹' {i} <;> simp [hinddef, h]
  have hindm : ∀ i, Measurable (ind i) := fun i ↦
    measurable_const.indicator (hB (measurableSet_singleton i))
  have hindi : ∀ i, Integrable (ind i) P := fun i ↦
    (integrable_const 1).indicator (hB (measurableSet_singleton i))
  have hVpt : ∀ ω, w (B ω) = ∑ i, ind i ω • w i := fun ω ↦ by
    rw [Finset.sum_eq_single (B ω)]
    · simp [hinddef]
    · intro j _ hj
      have : ω ∉ B ⁻¹' {j} := fun h ↦ hj h.symm
      simp [hinddef, this]
    · simp
  have hLi : ∀ i, Integrable (fun ω ↦ ind i ω • w i) P := fun i ↦ (hindi i).smul_const (w i)
  have hcond : P[fun ω ↦ w (B ω) | MeasurableSpace.comap (X + G) inferInstance] =ᵐ[P]
      fun ω ↦ ∑ i, P[ind i | MeasurableSpace.comap (X + G) inferInstance] ω • w i := by
    have e : (fun ω ↦ w (B ω)) = fun ω ↦ ∑ i, ind i ω • w i := funext hVpt
    rw [e]
    have h1 := condExp_finsetSum (μ := P) (s := Finset.univ) (fun i _ ↦ hLi i)
      (MeasurableSpace.comap (X + G) inferInstance)
    have hc : ∀ i, P[fun ω ↦ ind i ω • w i | MeasurableSpace.comap (X + G) inferInstance] =ᵐ[P]
        fun ω ↦ P[ind i | MeasurableSpace.comap (X + G) inferInstance] ω • w i :=
      fun i ↦ (((ContinuousLinearMap.id ℝ ℝ).smulRight (w i)).comp_condExp_comm (hindi i)
        (m := MeasurableSpace.comap (X + G) inferInstance)).symm
    have hall := ae_all_iff.2 hc
    filter_upwards [h1, hall] with ω hω1 hω2
    rw [show (fun ω ↦ ∑ i, ind i ω • w i) = ∑ i, fun ω ↦ ind i ω • w i from
      funext fun ω ↦ (Finset.sum_apply ω Finset.univ fun i ω ↦ ind i ω • w i).symm, hω1,
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hω2 i
  have hqae : ∀ᵐ ω ∂P, ∀ i,
      P[ind i | MeasurableSpace.comap (X + G) inferInstance] ω = q i (X ω + G ω) :=
    ae_all_iff.2 fun i ↦ condExp_label_eq hB hX hG hGlaw hind i
  have hEV : ∫ ω, w (B ω) ∂P = ∑ i, p i • w i := by
    rw [integral_congr_ae (ae_of_all _ hVpt), integral_finsetSum _ fun i _ ↦ hLi i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_const, integral_indicator_const _ (hB (measurableSet_singleton i)),
      smul_eq_mul, mul_one]
  have hpt : ∀ᵐ ω ∂P, ‖P[fun ω ↦ w (B ω) | MeasurableSpace.comap (X + G) inferInstance] ω -
      ∫ x, w (B x) ∂P‖ ^ 2 =
      ∑ i, ∑ j, ⟪w i, w j⟫ * ((q i (X ω + G ω) - p i) * (q j (X ω + G ω) - p j)) := by
    filter_upwards [hcond, hqae] with ω h1 h2
    rw [h1, hEV]
    simp only [h2]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring

  have hSpos : ∀ y, 0 < S y := marginalDensity_pos hX
  have hMS : ∀ i y, likelihood P X (ind i) y ≤ S y := fun i y ↦ by
    rw [hS, ← sum_likelihood_label_univ hX hB y]
    exact Finset.single_le_sum (fun j _ ↦ likelihood_nonneg (hn0 j) y) (Finset.mem_univ i)
  have hqb : ∀ i y, 0 ≤ q i y ∧ q i y ≤ 1 := fun i y ↦
    ⟨div_nonneg (likelihood_nonneg (hn0 i) y) (hSpos y).le, (div_le_one (hSpos y)).2 (hMS i y)⟩
  have hpb : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  set F : Fin n → Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i j y ↦
    (q i y - p i) * (q j y - p j) with hF
  have hFb : ∀ i j y, |F i j y| ≤ 1 := fun i j y ↦ by
    have h1 : |q i y - p i| ≤ 1 := abs_le.2 ⟨by linarith [hqb i y, hpb i], by
      linarith [hqb i y, hpb i]⟩
    have h2 : |q j y - p j| ≤ 1 := abs_le.2 ⟨by linarith [hqb j y, hpb j], by
      linarith [hqb j y, hpb j]⟩
    simp only [hF]
    rw [abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hqm : ∀ i, Measurable (q i) := fun i ↦
    (measurable_likelihood hX (hindm i)).div (measurable_marginalDensity hX)
  have hFm : ∀ i j, Measurable (F i j) := fun i j ↦
    ((hqm i).sub_const _).mul ((hqm j).sub_const _)
  have hYm : Measurable fun ω ↦ X ω + G ω := hX.add hG
  have hFi : ∀ i j, Integrable (fun ω ↦ ⟪w i, w j⟫ * F i j (X ω + G ω)) P := fun i j ↦
    (Integrable.of_bound ((hFm i j).comp hYm).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hFb i j _)).const_mul _
  have hFint : ∀ i j, ∫ ω, F i j (X ω + G ω) ∂P =
      ∫ y, (likelihood P X (ind i) y - p i * S y) * (likelihood P X (ind j) y - p j * S y) /
        S y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    intro i j
    have h := integral_comp_add_eq (T := fun ω ↦ (B ω, X ω)) (χ := Prod.snd) hT hG measurable_snd
      hGlaw hind (F := fun t ↦ F i j t.2) ((hFm i j).comp measurable_snd) (C := 1)
      fun t ↦ hFb i j t.2
    simp only at h
    rw [h]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only
    rw [integral_const_mul]
    have hS' : ∫ ω, likelihoodRatio (X ω) y ∂P = S y := rfl
    rw [hS']
    have := (hSpos y).ne'
    simp only [hF, hq]
    field_simp
  unfold varianceCondExp
  rw [integral_congr_ae hpt, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hFi i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hFi i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  exact hFint i j

end B0142
