module

public import B0142.Recovery.Bound
public import B0142.Recovery.Coordinates
public import B0142.Statements.Main
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω α H : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → α}
  {G : Ω → EuclideanSpace ℝ (Fin d)} {χ : α → EuclideanSpace ℝ (Fin d)}

theorem totalVariation_map_add_eq (hT : Measurable T) (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P) :
    totalVariation (P.map (fun ω ↦ χ (T ω) + G ω)) (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (∫ y, |marginalDensity P (fun ω ↦ χ (T ω)) y - 1|
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) / 2 := by
  have hX : Measurable (fun ω ↦ χ (T ω)) := hχ.comp hT
  unfold totalVariation
  have hi : Integrable (fun y ↦ ∫ ω, likelihoodRatio (χ (T ω)) y ∂P)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := integrable_marginalDensity hX
  have hS : Integrable (fun y ↦ ENNReal.ofReal (∫ ω, likelihoodRatio (χ (T ω)) y ∂P))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨(measurable_marginalDensity hX).ennreal_ofReal.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, eNorm_eq_self]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun y ↦ (marginalDensity_pos hX y).le)]
    exact ENNReal.ofReal_lt_top
  rw [map_add_eq_withDensity hT hG hχ hGlaw hind, tvDist_withDensity_self_eq_integral hS]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  show |1 - (ENNReal.ofReal (marginalDensity P (fun ω ↦ χ (T ω)) y)).toReal| = _
  rw [ENNReal.toReal_ofReal (marginalDensity_pos hX (P := P) y).le, abs_sub_comm]

theorem integral_norm_sq_condExp_le (hT : Measurable T) (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {v : α → H} (hv : Measurable v) (hvs : StronglyMeasurable fun ω ↦ v (T ω))
    (hv1 : ∀ ω, ‖v (T ω)‖ ≤ 1) :
    ∫ ω, ‖P[fun ω ↦ v (T ω) | MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω) inferInstance] ω -
        ∫ ω, v (T ω) ∂P‖ ^ 2 ∂P ≤
      2 ^ 42 / (∫ t, |t| ∂gaussianReal 0 1) ^ 2 *
        ∫ y, |marginalDensity P (fun ω ↦ χ (T ω)) y - 1|
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hX : Measurable (fun ω ↦ χ (T ω)) := hχ.comp hT
  have hYm : Measurable (fun ω ↦ χ (T ω) + G ω) := hX.add hG
  have hm : MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) := hYm.comap_le
  have hvi : Integrable (fun ω ↦ v (T ω)) P :=
    Integrable.of_bound hvs.aestronglyMeasurable 1 (ae_of_all _ hv1)
  set Z : Ω → H :=
    P[fun ω ↦ v (T ω) | MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω) inferInstance] with hZ
  have hUs : StronglyMeasurable fun ω ↦ Z ω - ∫ ω, v (T ω) ∂P :=
    (stronglyMeasurable_condExp.mono hm).sub stronglyMeasurable_const
  refine integral_norm_sq_le_of_orthonormal hUs fun k e he ↦ ?_
  set w : Fin k → α → ℝ := fun j τ ↦ max (-1) (min 1 ⟪e j, v τ⟫) with hwdef
  have hwT : ∀ j ω, w j (T ω) = ⟪e j, v (T ω)⟫ := by
    intro j ω
    have h1 : |⟪e j, v (T ω)⟫| ≤ 1 := by
      have := abs_real_inner_le_norm (e j) (v (T ω))
      rw [he.1 j, one_mul] at this
      exact this.trans (hv1 ω)
    rw [abs_le] at h1
    simp only [hwdef]
    rw [min_eq_right h1.2, max_eq_right h1.1]
  have hwm : ∀ j, Measurable (w j) := fun j ↦
    measurable_const.max (measurable_const.min
      ((continuous_const.inner continuous_id).measurable.comp hv))
  have hwb : ∀ j τ, |w j τ| ≤ 1 := by
    intro j τ
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  set V : Ω → EuclideanSpace ℝ (Fin (k + 1)) := fun ω ↦ extendedCoordinates e (v (T ω))
    with hVdef
  have hVm : Measurable V := (continuous_extendedCoordinates e).measurable.comp (hv.comp hT)
  have hV1 : ∀ ω, ‖V ω‖ = 1 := fun ω ↦ norm_extendedCoordinates he (hv1 ω)
  have step : ∀ j, ∫ ω, ⟪e j, Z ω - ∫ ω, v (T ω) ∂P⟫ ^ 2 ∂P =
      ∫ y, (∫ ω, V ω (Fin.castSucc j) * (likelihoodRatio (χ (T ω)) y -
        marginalDensity P (fun ω ↦ χ (T ω)) y) ∂P) ^ 2 /
          marginalDensity P (fun ω ↦ χ (T ω)) y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    intro j
    have h1 := integral_sq_condExp_sub_eq hT hG hχ hGlaw hind (hwm j) (C := 1) (hwb j)
    have hfun : (fun ω ↦ w j (T ω)) = fun ω ↦ ⟪e j, v (T ω)⟫ := funext (hwT j)
    have hcomm := (innerSL ℝ (e j)).comp_condExp_comm
      (m := MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω) inferInstance) hvi
    rw [← hZ] at hcomm
    have hc1 : (⇑(innerSL ℝ (e j)) ∘ fun ω ↦ v (T ω)) = fun ω ↦ ⟪e j, v (T ω)⟫ := by
      funext ω
      simp
    rw [hc1] at hcomm
    have hint : ∫ ω, ⟪e j, v (T ω)⟫ ∂P = ⟪e j, ∫ ω, v (T ω) ∂P⟫ := integral_inner hvi (e j)
    have h2 : ∫ ω, ⟪e j, Z ω - ∫ ω, v (T ω) ∂P⟫ ^ 2 ∂P =
        ∫ ω, (P[fun ω ↦ w j (T ω) | MeasurableSpace.comap (fun ω ↦ χ (T ω) + G ω)
          inferInstance] ω - ∫ ω, w j (T ω) ∂P) ^ 2 ∂P := by
      rw [hfun, hint]
      refine integral_congr_ae (hcomm.mono fun ω hω ↦ ?_)
      simp only [Function.comp_apply, innerSL_apply_apply] at hω
      simp only [inner_sub_right]
      rw [← hω]
    rw [h2, h1]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only
    congr 2
    rw [← integral_mul_centred_eq hX (w := fun ω ↦ w j (T ω))
      ((hwm j).comp hT).aestronglyMeasurable
      (fun ω ↦ hwb j (T ω)) y]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [hVdef]
    rw [extendedCoordinates_castSucc, hwT]
  simp_rw [step]
  exact sum_integral_sq_div_le hX hVm hV1

end B0142
