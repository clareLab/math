module

public import B0139.Commutant.Lower

@[expose] public section

namespace B0139

open Module Finset LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

noncomputable def restrictIsometry (A : V ≃ₗᵢ[ℂ] V) (R : Submodule ℂ V)
    (hA : ∀ v ∈ R, A v ∈ R) : R ≃ₗᵢ[ℂ] R :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := A.toLinearEquiv.toLinearMap.restrict hA
      norm_map' := fun x => by
        change ‖A (x : V)‖ = ‖(x : V)‖
        exact A.norm_map x }
    (LinearMap.injective_iff_surjective.1 (fun x y hxy => by
      apply Subtype.ext
      have := congrArg Subtype.val hxy
      exact A.injective this))

theorem restrictIsometry_apply (A : V ≃ₗᵢ[ℂ] V) (R : Submodule ℂ V) (hA : ∀ v ∈ R, A v ∈ R)
    (x : R) : (restrictIsometry A R hA x : V) = A x := rfl

noncomputable def restrictFamily (U : Fin h → V ≃ₗᵢ[ℂ] V) {R : Submodule ℂ V}
    (hR : IsInvariantUnder U R) : Fin h → R ≃ₗᵢ[ℂ] R :=
  fun j => restrictIsometry (U j) R (hR j)

theorem restrictFamily_apply (U : Fin h → V ≃ₗᵢ[ℂ] V) {R : Submodule ℂ V}
    (hR : IsInvariantUnder U R) (j : Fin h) (x : R) :
    (restrictFamily U hR j x : V) = U j x := rfl

noncomputable def projectionTo (R : Submodule ℂ V) : V →ₗ[ℂ] R :=
  (R.orthogonalProjectionOnto : V →L[ℂ] R)

theorem coe_projectionTo (R : Submodule ℂ V) (v : V) :
    (projectionTo R v : V) = projectionOnto R v := rfl

theorem projectionTo_subtype (R : Submodule ℂ V) (x : R) : projectionTo R (x : V) = x :=
  Subtype.ext (by rw [coe_projectionTo, projectionOnto_eq_self R x.2])

theorem adjoint_subtype (R : Submodule ℂ V) :
    LinearMap.adjoint R.subtype = projectionTo R := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  rw [Submodule.coe_inner, coe_projectionTo, inner_projectionOnto_left_eq_right,
    projectionOnto_eq_self R y.2]
  rfl

theorem adjoint_projectionTo (R : Submodule ℂ V) :
    LinearMap.adjoint (projectionTo R) = R.subtype := by
  rw [← adjoint_subtype, LinearMap.adjoint_adjoint]

theorem norm_projectionTo_le (R : Submodule ℂ V) (v : V) : ‖projectionTo R v‖ ≤ ‖v‖ := by
  change ‖(projectionTo R v : V)‖ ≤ ‖v‖
  rw [coe_projectionTo]
  exact norm_projectionOnto_le R v

theorem hilbertSchmidtNormSq_conj_restrict (R : Submodule ℂ V) (X : R →ₗ[ℂ] R) :
    hilbertSchmidtNormSq (R.subtype ∘ₗ X ∘ₗ projectionTo R) = hilbertSchmidtNormSq X := by
  rw [hilbertSchmidtNormSq_comp_left _ (fun v => rfl),
    ← hilbertSchmidtNormSq_adjoint (X ∘ₗ projectionTo R), LinearMap.adjoint_comp,
    adjoint_projectionTo, hilbertSchmidtNormSq_comp_left _ (fun v => rfl),
    hilbertSchmidtNormSq_adjoint]

theorem hilbertSchmidtNormSq_compress_le (R : Submodule ℂ V) (X : V →ₗ[ℂ] V) :
    hilbertSchmidtNormSq (projectionTo R ∘ₗ X ∘ₗ R.subtype) ≤ hilbertSchmidtNormSq X := by
  refine (hilbertSchmidtNormSq_comp_le_left _ (norm_projectionTo_le R) _).trans ?_
  refine hilbertSchmidtNormSq_comp_le_right _ (fun v => ?_) X
  rw [adjoint_subtype]
  exact norm_projectionTo_le R v

theorem projectionTo_isometry {U : Fin h → V ≃ₗᵢ[ℂ] V} {R : Submodule ℂ V}
    (hR : IsInvariantUnder U R) (j : Fin h) (v : V) :
    projectionTo R (U j v) = restrictFamily U hR j (projectionTo R v) := by
  apply Subtype.ext
  rw [restrictFamily_apply, coe_projectionTo, coe_projectionTo]
  exact (hR.isCommuting_projectionOnto j v).symm

theorem HasSpectralGap.restrict {U : Fin h → V ≃ₗᵢ[ℂ] V} {κ : ℝ} (hκ : 0 < κ)
    (hG : HasSpectralGap U κ) {R : Submodule ℂ V} (hR : IsInvariantUnder U R) :
    HasSpectralGap (restrictFamily U hR) κ := by
  intro T
  set T' : V →ₗ[ℂ] V := R.subtype ∘ₗ T ∘ₗ projectionTo R
  obtain ⟨Z, hZ, hle⟩ := hG T'
  refine ⟨projectionTo R ∘ₗ Z ∘ₗ R.subtype, fun j x => ?_, ?_⟩
  · simp only [LinearMap.comp_apply, Submodule.coe_subtype]
    rw [← projectionTo_isometry hR j, hZ j]
    rfl
  · have hcomm : ∀ j, commutator (U j) T' =
        R.subtype ∘ₗ commutator (restrictFamily U hR j) T ∘ₗ projectionTo R := by
      intro j
      refine LinearMap.ext fun v => ?_
      simp only [commutator, T', LinearMap.sub_apply, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
        map_sub]
      rw [projectionTo_isometry hR j, restrictFamily_apply]
    have hsum : ∑ j, hilbertSchmidtNormSq (commutator (U j) T') =
        ∑ j, hilbertSchmidtNormSq (commutator (restrictFamily U hR j) T) :=
      Finset.sum_congr rfl fun j _ => by rw [hcomm, hilbertSchmidtNormSq_conj_restrict]
    have hT : T - projectionTo R ∘ₗ Z ∘ₗ R.subtype =
        projectionTo R ∘ₗ (T' - Z) ∘ₗ R.subtype := by
      refine LinearMap.ext fun x => ?_
      simp only [T', LinearMap.sub_apply, LinearMap.comp_apply, map_sub, Submodule.coe_subtype]
      rw [projectionTo_subtype, projectionTo_subtype]
    have hcmp := hilbertSchmidtNormSq_compress_le R (T' - Z)
    rw [hT, ← hsum]
    have := mul_le_mul_of_nonneg_left hcmp hκ.le
    linarith

omit [FiniteDimensional ℂ V] in
theorem finrank_map_subtype (R : Submodule ℂ V) (X : Submodule ℂ R) :
    finrank ℂ ↥(X.map R.subtype) = finrank ℂ X :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ R.injective_subtype X)).symm

omit [FiniteDimensional ℂ V] in
theorem subspaceDistance_map_subtype (R : Submodule ℂ V) (X Y : Submodule ℂ R) :
    subspaceDistance (X.map R.subtype) (Y.map R.subtype) = subspaceDistance X Y := by
  rw [subspaceDistance, subspaceDistance, ← Submodule.map_inf _ R.injective_subtype,
    finrank_map_subtype, finrank_map_subtype, finrank_map_subtype]

theorem map_restrictFamily {U : Fin h → V ≃ₗᵢ[ℂ] V} {R : Submodule ℂ V}
    (hR : IsInvariantUnder U R) (j : Fin h) (X : Submodule ℂ R) :
    (X.map (restrictFamily U hR j).toLinearEquiv.toLinearMap).map R.subtype =
      (X.map R.subtype).map (U j).toLinearEquiv.toLinearMap := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  rfl

theorem mapDefect_restrict {U : Fin h → V ≃ₗᵢ[ℂ] V} {R : Submodule ℂ V}
    (hR : IsInvariantUnder U R) (X : Submodule ℂ R) :
    mapDefect (restrictFamily U hR) X = mapDefect U (X.map R.subtype) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← subspaceDistance_map_subtype, map_restrictFamily]

theorem isInvariantUnder_map_subtype {U : Fin h → V ≃ₗᵢ[ℂ] V} {R : Submodule ℂ V}
    (hR : IsInvariantUnder U R) {X : Submodule ℂ R}
    (hX : IsInvariantUnder (restrictFamily U hR) X) : IsInvariantUnder U (X.map R.subtype) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact ⟨_, hX j x hx, rfl⟩

theorem semistable_mapDefect_of_le (U : Fin h → V ≃ₗᵢ[ℂ] V) {κ : ℝ} (hh : 0 < h)
    (hκ : 0 < κ) (hG : HasSpectralGap U κ) {R W : Submodule ℂ V} (hR : IsInvariantUnder U R)
    (hWR : W ≤ R)
    (hss : ∀ Y, IsInvariantUnder U Y → Y ≤ R →
      finrank ℂ R * finrank ℂ ↥(W ⊓ Y) ≤ finrank ℂ W * finrank ℂ Y) :
    κ * h * finrank ℂ W * ((finrank ℂ R : ℝ) - finrank ℂ W) ≤ finrank ℂ R * mapDefect U W := by
  set W' : Submodule ℂ R := W.comap R.subtype
  have hW' : W'.map R.subtype = W := by
    rw [Submodule.map_comap_subtype]
    exact inf_eq_right.2 hWR
  have hfW : finrank ℂ W' = finrank ℂ W := by rw [← finrank_map_subtype, hW']
  have hss' : ∀ Y : Submodule ℂ R, IsInvariantUnder (restrictFamily U hR) Y →
      finrank ℂ R * finrank ℂ ↥(W' ⊓ Y) ≤ finrank ℂ W' * finrank ℂ Y := by
    intro Y hY
    have h1 := hss _ (isInvariantUnder_map_subtype hR hY) (Submodule.map_subtype_le R Y)
    rw [← finrank_map_subtype R (W' ⊓ Y), Submodule.map_inf _ R.injective_subtype, hW', hfW,
      ← finrank_map_subtype R Y]
    exact h1
  have := semistable_mapDefect (restrictFamily U hR) hh hκ (hG.restrict hκ hR) W' hss'
  rw [hfW, mapDefect_restrict, hW'] at this
  exact this

end B0139
