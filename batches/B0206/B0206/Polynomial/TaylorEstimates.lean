module

public import B0206.Polynomial.Remainder
public import B0206.Statements.Auxiliary

@[expose] public section

namespace B0206.Polynomial

open B0206 B0206.Base Finset Filter Topology Metric Set
open scoped ContDiff

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)

section Continuity

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem continuous_taylor_param {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X × CoordinateSpace 𝔤 → V} (hF : ContDiff ℝ ∞ F) :
    Continuous (fun x => taylor σ D (fun y => F (x, y))) :=
  (continuous_taylorJet σ D).comp (continuous_pi fun m =>
    continuous_iteratedFDeriv_slice_right hF m (g := fun _ => 0) continuous_const)

theorem contDiff_toFunction_param (q : PolynomialSpace σ D V) (s : ℝ) :
    ContDiff ℝ ∞ (fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 =>
      toFunction σ D q (σ.coordinateMul p.1 (σ.coordinateDilation s p.2))) := by
  have h1 := contDiff_coordinateMul_comp σ (contDiff_fst (𝕜 := ℝ)
    (E := CoordinateSpace 𝔤) (F := CoordinateSpace 𝔤))
    ((σ.coordinateDilation s).contDiff.comp contDiff_snd)
  have h3 := (contDiff_toFunction σ q).comp h1
  simp only [Function.comp_def] at h3
  exact h3

theorem continuous_transferDefect : Continuous (transferDefect (σ := σ) (D := D) (V := V)) := by
  unfold transferDefect
  refine _root_.continuous_finsetSum _ fun i _ => ?_
  have hc := continuous_taylor_param σ (D := D)
    (contDiff_toFunction_param σ (polynomialBasis σ D V i) 1)
  have hS := LinearMap.continuous_of_finiteDimensional
    (scaledEquiv σ D V (fun _ => 1) (fun _ => one_ne_zero)).toLinearMap
  exact (hS.comp (hc.sub continuous_const)).norm

end Continuity

noncomputable def constantTerm (D : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : PolynomialSpace σ D V →ₗ[ℝ] V :=
  LinearMap.proj (0 : CoordinateSpace 𝔤) ∘ₗ (homogeneousSpace σ D V ((0 : Fin (D + 1)) : ℕ)).subtype
    ∘ₗ LinearMap.proj (0 : Fin (D + 1))

variable (h2 : 2 ≤ σ.step)

abbrev HorizontalSpace : Type := EuclideanSpace ℝ (Fin σ.horizontalRank)

noncomputable abbrev bumpGradient : CoordinateSpace 𝔤 → HorizontalSpace σ :=
  horizontalGradient σ h2 (horizontalVector σ)

include h2 in
theorem exists_transferDefect_bound : ∃ C : ℝ, ∀ h : CoordinateSpace 𝔤,
    σ.coordinateDist 0 h ≤ 100 / 99 →
      transferDefect (σ := σ) (D := homDim σ) (V := HorizontalSpace σ) h ≤ C := by
  have hK := isCompact_coordinateDist_le σ h2 (R := 100 / 99) (by norm_num)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_transferDefect σ (D := homDim σ) (V := HorizontalSpace σ)).continuousOn
  exact ⟨C, fun h hh => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hC h hh))⟩

noncomputable def transferDefectBound : ℝ :=
  max 1 (Classical.choose (exists_transferDefect_bound σ h2))

theorem one_le_transferDefectBound : 1 ≤ transferDefectBound σ h2 := le_max_left _ _

theorem transferDefect_le_transferDefectBound {h : CoordinateSpace 𝔤}
    (hh : σ.coordinateDist 0 h ≤ 100 / 99) :
    transferDefect (σ := σ) (D := homDim σ) (V := HorizontalSpace σ) h ≤ transferDefectBound σ h2 :=
  (Classical.choose_spec (exists_transferDefect_bound σ h2) h hh).trans (le_max_right _ _)

noncomputable def constantScale : ℝ :=
  max 1 ‖LinearMap.toContinuousLinearMap (constantTerm σ (homDim σ) (HorizontalSpace σ) ∘ₗ
    (scaledEquiv σ (homDim σ) (HorizontalSpace σ) (fun _ => 1)
      (fun _ => one_ne_zero)).symm.toLinearMap)‖

theorem one_le_constantScale : 1 ≤ constantScale σ := le_max_left _ _

noncomputable abbrev nodeWeight :
    CoordinateIndex σ (homDim σ) (HorizontalSpace σ) → ℝ :=
  scaleWeight (transferDefectBound σ h2) (constantScale σ)

theorem nodeWeight_pos (i : CoordinateIndex σ (homDim σ) (HorizontalSpace σ)) :
    0 < nodeWeight σ h2 i :=
  scaleWeight_pos (one_le_transferDefectBound σ h2) (by linarith [one_le_constantScale σ]) i

noncomputable def nodeEquiv : PolynomialSpace σ (homDim σ) (HorizontalSpace σ) ≃ₗ[ℝ]
    EuclideanSpace ℝ (CoordinateIndex σ (homDim σ) (HorizontalSpace σ)) :=
  scaledEquiv σ (homDim σ) (HorizontalSpace σ) (nodeWeight σ h2)
    (fun i => (nodeWeight_pos σ h2 i).ne')

noncomputable def nodeIsometry :
    EuclideanSpace ℝ (CoordinateIndex σ (homDim σ) (HorizontalSpace σ))
    ≃ₗᵢ[ℝ] EuclideanSpace ℝ
      (Fin (Fintype.card (CoordinateIndex σ (homDim σ) (HorizontalSpace σ)))) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin _)

noncomputable abbrev gradientTaylor (ζ : CoordinateSpace 𝔤) (τ : ℝ) :
    PolynomialSpace σ (homDim σ) (HorizontalSpace σ) :=
  scaledTaylor σ (homDim σ) (bumpGradient σ h2) ζ τ

theorem contDiff_bumpGradient : ContDiff ℝ ∞ (bumpGradient σ h2) :=
  contDiff_horizontalGradient σ h2 _

theorem bumpGradient_eventuallyEq_zero (ζ : CoordinateSpace 𝔤)
    (hζ : 1 ≤ σ.coordinateDist 0 ζ) : bumpGradient σ h2 =ᶠ[𝓝 ζ] 0 :=
  horizontalGradient_eventuallyEq_zero_of_le σ h2 _ hζ

theorem exists_coefficient_bound : ∃ C : ℝ, ∀ ζ : CoordinateSpace 𝔤,
    ‖nodeEquiv σ h2 (gradientTaylor σ h2 ζ 1)‖ ≤ C := by
  have hF : ContDiff ℝ ∞ (fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 =>
      bumpGradient σ h2 (σ.coordinateMul p.1 (σ.coordinateDilation 1 p.2))) := by
    have h1 := contDiff_coordinateMul_comp σ (contDiff_fst (𝕜 := ℝ)
      (E := CoordinateSpace 𝔤) (F := CoordinateSpace 𝔤))
      ((σ.coordinateDilation 1).contDiff.comp contDiff_snd)
    have h3 := (contDiff_bumpGradient σ h2).comp h1
    simp only [Function.comp_def] at h3
    exact h3
  have hc : Continuous (fun ζ => nodeEquiv σ h2 (gradientTaylor σ h2 ζ 1)) :=
    (LinearMap.continuous_of_finiteDimensional (nodeEquiv σ h2).toLinearMap).comp
      (continuous_taylor_param σ hF)
  have hK := isCompact_coordinateDist_le σ h2 (R := 1) one_pos
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, fun ζ => ?_⟩
  by_cases hζ : σ.coordinateDist 0 ζ ≤ 1
  · exact (hC ζ hζ).trans (le_max_left _ _)
  · have h0 : gradientTaylor σ h2 ζ 1 = 0 := scaledTaylor_eq_zero σ h2 (D := homDim σ)
      (g := bumpGradient σ h2) (bumpGradient_eventuallyEq_zero σ h2) (not_le.1 hζ).le 1
    rw [h0, LinearEquiv.map_zero, norm_zero]
    exact le_max_right _ _

noncomputable def coefficientBound : ℝ := Classical.choose (exists_coefficient_bound σ h2)

noncomputable abbrev nodeRemainder (p : ℝ × (CoordinateSpace 𝔤 × CoordinateSpace 𝔤)) :
    PolynomialSpace σ (homDim σ) (HorizontalSpace σ) :=
  taylor σ (homDim σ) (fun y => remainder σ (bumpGradient σ h2) (homDim σ)
    (p.1, (σ.coordinateMul p.2.2 (σ.coordinateDilation (1 / 100) y), p.2.1)))

theorem contDiff_nodeRemainder_param : ContDiff ℝ ∞
    (fun q : (ℝ × (CoordinateSpace 𝔤 × CoordinateSpace 𝔤)) × CoordinateSpace 𝔤 =>
      remainder σ (bumpGradient σ h2) (homDim σ)
        (q.1.1, (σ.coordinateMul q.1.2.2 (σ.coordinateDilation (1 / 100) q.2), q.1.2.1))) := by
  have hm := contDiff_coordinateMul_comp σ
    (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
    ((σ.coordinateDilation (1 / 100)).contDiff.comp (contDiff_snd (𝕜 := ℝ)
      (E := ℝ × (CoordinateSpace 𝔤 × CoordinateSpace 𝔤)) (F := CoordinateSpace 𝔤)))
  have hin : ContDiff ℝ ∞ (fun q : (ℝ × (CoordinateSpace 𝔤 × CoordinateSpace 𝔤)) ×
      CoordinateSpace 𝔤 => (q.1.1, (σ.coordinateMul q.1.2.2
        (σ.coordinateDilation (1 / 100) q.2), q.1.2.1))) :=
    (contDiff_fst.comp contDiff_fst).prodMk (hm.prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))
  have h3 := (contDiff_remainder σ (contDiff_bumpGradient σ h2) (D := homDim σ)).comp hin
  simp only [Function.comp_def] at h3
  exact h3

theorem exists_remainder_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ ({ζ : CoordinateSpace 𝔤 | σ.coordinateDist 0 ζ ≤ 3} ×ˢ
      {h : CoordinateSpace 𝔤 | σ.coordinateDist 0 h ≤ 100 / 99}),
      ‖nodeEquiv σ h2 (nodeRemainder σ h2 p)‖ ≤ C := by
  have hc : Continuous (fun p => nodeEquiv σ h2 (nodeRemainder σ h2 p)) :=
    (LinearMap.continuous_of_finiteDimensional (nodeEquiv σ h2).toLinearMap).comp
      (continuous_taylor_param σ (contDiff_nodeRemainder_param σ h2))
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_coordinateDist_le σ h2 (R := 3) (by norm_num)).prod
      (isCompact_coordinateDist_le σ h2 (R := 100 / 99) (by norm_num)))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun p hp => (hC p hp).trans (le_max_left _ _)⟩

noncomputable def remainderBound : ℝ := Classical.choose (exists_remainder_bound σ h2)

end B0206.Polynomial
