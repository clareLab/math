module

public import B0142.Model.Density
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}

noncomputable def likelihood (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (W : Ω → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, W ω * likelihoodRatio (X ω) y ∂P

noncomputable def marginalDensity (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, likelihoodRatio (X ω) y ∂P

variable {X : Ω → EuclideanSpace ℝ (Fin d)}

theorem marginalDensity_pos [IsProbabilityMeasure P] (hX : Measurable X)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < marginalDensity P X y := by
  unfold marginalDensity
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (likelihoodRatio_pos _ _).le)
    (integrable_likelihoodRatio_comp hX y)]
  have : Function.support (fun ω ↦ likelihoodRatio (X ω) y) = univ :=
    Set.eq_univ_of_forall fun ω ↦ Function.mem_support.2 (likelihoodRatio_pos _ _).ne'
  rw [this, measure_univ]
  exact one_pos

theorem measurable_likelihood (hX : Measurable X) {W : Ω → ℝ} (hW : Measurable W) [SFinite P] :
    Measurable (likelihood P X W) := by
  have h : StronglyMeasurable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) ↦
      W ω * likelihoodRatio (X ω) y) :=
    ((hW.comp measurable_snd).mul (measurable_likelihoodRatio.comp
      ((hX.comp measurable_snd).prodMk measurable_fst))).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem measurable_marginalDensity (hX : Measurable X) [SFinite P] :
    Measurable (marginalDensity P X) := by
  have h : StronglyMeasurable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) ↦
      likelihoodRatio (X ω) y) :=
    (measurable_likelihoodRatio.comp
      ((hX.comp measurable_snd).prodMk measurable_fst)).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem abs_likelihood_le [IsProbabilityMeasure P] (hX : Measurable X) {W : Ω → ℝ} {C : ℝ}
    (hC : ∀ ω, |W ω| ≤ C)
    (y : EuclideanSpace ℝ (Fin d)) : |likelihood P X W y| ≤ C * marginalDensity P X y := by
  unfold likelihood marginalDensity
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun ω ↦ abs_nonneg _)
    ((integrable_likelihoodRatio_comp hX y).const_mul C) (ae_of_all _ fun ω ↦ ?_))
  simp only
  rw [abs_mul, abs_of_pos (likelihoodRatio_pos _ _)]
  exact mul_le_mul_of_nonneg_right (hC ω) (likelihoodRatio_pos _ _).le

theorem nonneg_of_abs_le [IsProbabilityMeasure P] {W : Ω → ℝ} {C : ℝ}
    (hC : ∀ ω, |W ω| ≤ C) : 0 ≤ C := by
  obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  exact (abs_nonneg _).trans (hC ω)

variable {T : Ω → α} {G : Ω → EuclideanSpace ℝ (Fin d)} {χ : α → EuclideanSpace ℝ (Fin d)}

theorem condExp_eq_likelihood_div [IsProbabilityMeasure P] (hT : Measurable T)
    (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {w : α → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ τ, |w τ| ≤ C) :
    P[fun ω ↦ w (T ω) | MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω) inferInstance] =ᵐ[P]
      fun ω ↦ likelihood P (fun ω ↦ χ (T ω)) (fun ω ↦ w (T ω)) (χ (T ω) + G ω) /
        marginalDensity P (fun ω ↦ χ (T ω)) (χ (T ω) + G ω) := by
  set Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ χ (T ω) + G ω with hYdef
  set N := likelihood P (fun ω ↦ χ (T ω)) (fun ω ↦ w (T ω)) with hN
  set S := marginalDensity P (fun ω ↦ χ (T ω)) with hS
  have hYm : Measurable Y := (hχ.comp hT).add hG
  have hX : Measurable (fun ω ↦ χ (T ω)) := hχ.comp hT
  have hWm : Measurable (fun ω ↦ w (T ω)) := hw.comp hT
  have hC' : ∀ ω, |w (T ω)| ≤ C := fun ω ↦ hC (T ω)
  have hC0 : 0 ≤ C := nonneg_of_abs_le (P := P) hC'
  have hSpos : ∀ y, 0 < S y := marginalDensity_pos hX
  have hNm : Measurable N := measurable_likelihood hX hWm
  have hSm : Measurable S := measurable_marginalDensity hX
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ N y / S y with hg
  have hgm : Measurable g := hNm.div hSm
  have hgle : ∀ y, |g y| ≤ C := by
    intro y
    rw [hg, abs_div, abs_of_pos (hSpos y), div_le_iff₀ (hSpos y)]
    exact abs_likelihood_le hX hC' y
  have hgY : Integrable (fun ω ↦ g (Y ω)) P :=
    Integrable.of_bound (hgm.comp hYm).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hgle _)
  have hwT : Integrable (fun ω ↦ w (T ω)) P :=
    Integrable.of_bound hWm.aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC' ω)
  have hm : MeasurableSpace.comap Y inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hYm.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hwT
    (fun s _ _ ↦ hgY.integrableOn) (fun s hs _ ↦ ?_)
    ((hgm.comp (comap_measurable Y)).aestronglyMeasurable)).symm
  obtain ⟨A, hA, rfl⟩ := hs
  have hA' : MeasurableSet (Y ⁻¹' A) := hYm hA
  rw [← integral_indicator hA', ← integral_indicator hA']
  have e1 : ∀ ω, (Y ⁻¹' A).indicator (fun ω ↦ g (Y ω)) ω = A.indicator g (Y ω) :=
    fun ω ↦ Set.indicator_comp_right (g := g) Y
  have e2 : ∀ ω, (Y ⁻¹' A).indicator (fun ω ↦ w (T ω)) ω =
      A.indicator (fun _ ↦ (1 : ℝ)) (Y ω) * w (T ω) := by
    intro ω
    by_cases h : Y ω ∈ A
    · rw [Set.indicator_of_mem (show ω ∈ Y ⁻¹' A from h), Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem (show ω ∉ Y ⁻¹' A from h), Set.indicator_of_notMem h,
        zero_mul]
  simp_rw [e1, e2]
  have l1 := integral_comp_add_eq hT hG hχ hGlaw hind
    (F := fun p : α × EuclideanSpace ℝ (Fin d) ↦ A.indicator g p.2)
    ((hgm.indicator hA).comp measurable_snd) (C := C) (fun p ↦ by
      by_cases h : p.2 ∈ A
      · simp only [Set.indicator_of_mem h]
        exact hgle _
      · simp only [Set.indicator_of_notMem h, abs_zero]
        exact hC0)
  have l2 := integral_comp_add_eq hT hG hχ hGlaw hind
    (F := fun p : α × EuclideanSpace ℝ (Fin d) ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2 * w p.1)
    (((measurable_const.indicator hA).comp measurable_snd).mul (hw.comp measurable_fst))
    (C := C) (fun p ↦ by
      by_cases h : p.2 ∈ A
      · simp only [Set.indicator_of_mem h, one_mul]
        exact hC _
      · simp only [Set.indicator_of_notMem h, zero_mul, abs_zero]
        exact hC0)
  simp only at l1 l2
  rw [l1, l2]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  by_cases h : y ∈ A
  · simp only [Set.indicator_of_mem h, one_mul]
    show N y / S y * S y = N y
    exact div_mul_cancel₀ _ (hSpos y).ne'
  · simp only [Set.indicator_of_notMem h, zero_mul]

theorem integral_sq_condExp_sub_eq [IsProbabilityMeasure P] (hT : Measurable T)
    (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {w : α → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ τ, |w τ| ≤ C) :
    ∫ ω, (P[fun ω ↦ w (T ω) | MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω) inferInstance] ω -
        ∫ ω, w (T ω) ∂P) ^ 2 ∂P =
      ∫ y, (likelihood P (fun ω ↦ χ (T ω)) (fun ω ↦ w (T ω)) y -
        (∫ ω, w (T ω) ∂P) * marginalDensity P (fun ω ↦ χ (T ω)) y) ^ 2 /
          marginalDensity P (fun ω ↦ χ (T ω)) y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  set N := likelihood P (fun ω ↦ χ (T ω)) (fun ω ↦ w (T ω)) with hN
  set S := marginalDensity P (fun ω ↦ χ (T ω)) with hS
  set c := ∫ ω, w (T ω) ∂P with hc
  have hX : Measurable (fun ω ↦ χ (T ω)) := hχ.comp hT
  have hWm : Measurable (fun ω ↦ w (T ω)) := hw.comp hT
  have hC' : ∀ ω, |w (T ω)| ≤ C := fun ω ↦ hC (T ω)
  have hSpos : ∀ y, 0 < S y := marginalDensity_pos hX
  have hgm : Measurable (fun y ↦ N y / S y) :=
    (measurable_likelihood hX hWm).div (measurable_marginalDensity hX)
  have hgle : ∀ y, |N y / S y| ≤ C := by
    intro y
    rw [abs_div, abs_of_pos (hSpos y), div_le_iff₀ (hSpos y)]
    exact abs_likelihood_le hX hC' y
  rw [integral_congr_ae ((condExp_eq_likelihood_div hT hG hχ hGlaw hind hw hC).mono
    fun ω h ↦ by rw [h])]
  have l := integral_comp_add_eq hT hG hχ hGlaw hind
    (F := fun p : α × EuclideanSpace ℝ (Fin d) ↦ (N p.2 / S p.2 - c) ^ 2)
    (((hgm.comp measurable_snd).sub measurable_const).pow_const 2) (C := (C + |c|) ^ 2)
    (fun p ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : |N p.2 / S p.2 - c| ≤ C + |c| :=
        (abs_sub _ _).trans (add_le_add (hgle _) le_rfl)
      calc (N p.2 / S p.2 - c) ^ 2 = |N p.2 / S p.2 - c| ^ 2 := (sq_abs _).symm
        _ ≤ (C + |c|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2)
  simp only at l
  rw [l]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  rw [integral_const_mul]
  have hS' : ∫ ω, likelihoodRatio (χ (T ω)) y ∂P = S y := rfl
  rw [hS']
  have hs := (hSpos y).ne'
  field_simp

end B0142
