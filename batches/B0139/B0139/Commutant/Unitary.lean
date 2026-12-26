module

public import B0139.Commutant.Subspace

@[expose] public section

namespace B0139

open Module Finset LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

def IsInvariantUnder (U : Fin h → V ≃ₗᵢ[ℂ] V) (Y : Submodule ℂ V) : Prop :=
  ∀ j, ∀ v ∈ Y, U j v ∈ Y

def IsCommuting (U : Fin h → V ≃ₗᵢ[ℂ] V) (T : V →ₗ[ℂ] V) : Prop :=
  ∀ j v, U j (T v) = T (U j v)

noncomputable def commutator (A : V ≃ₗᵢ[ℂ] V) (T : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  A.toLinearEquiv.toLinearMap ∘ₗ T - T ∘ₗ A.toLinearEquiv.toLinearMap

def HasSpectralGap (U : Fin h → V ≃ₗᵢ[ℂ] V) (κ : ℝ) : Prop :=
  ∀ T : V →ₗ[ℂ] V, ∃ Z, IsCommuting U Z ∧
    κ * hilbertSchmidtNormSq (T - Z) ≤ (1 / h) * ∑ j, hilbertSchmidtNormSq (commutator (U j) T)

noncomputable def mapDefect (U : Fin h → V ≃ₗᵢ[ℂ] V) (W : Submodule ℂ V) : ℝ :=
  ∑ j, subspaceDistance W (W.map (U j).toLinearEquiv.toLinearMap)

theorem mapDefect_nonneg (U : Fin h → V ≃ₗᵢ[ℂ] V) (W : Submodule ℂ V) : 0 ≤ mapDefect U W :=
  Finset.sum_nonneg fun _ _ => subspaceDistance_nonneg _ _

omit [FiniteDimensional ℂ V] in
theorem finrank_map_isometry (A : V ≃ₗᵢ[ℂ] V) (W : Submodule ℂ V) :
    finrank ℂ ↥(W.map A.toLinearEquiv.toLinearMap) = finrank ℂ W :=
  LinearEquiv.finrank_map_eq A.toLinearEquiv W

theorem IsInvariantUnder.map_eq {U : Fin h → V ≃ₗᵢ[ℂ] V} {Y : Submodule ℂ V}
    (hY : IsInvariantUnder U Y) (j : Fin h) : Y.map (U j).toLinearEquiv.toLinearMap = Y := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ (finrank_map_isometry (U j) Y)
  rintro _ ⟨v, hv, rfl⟩
  exact hY j v hv

theorem IsInvariantUnder.exists_preimage {U : Fin h → V ≃ₗᵢ[ℂ] V} {Y : Submodule ℂ V}
    (hY : IsInvariantUnder U Y) (j : Fin h) {y : V} (hy : y ∈ Y) : ∃ v ∈ Y, U j v = y := by
  rw [← hY.map_eq j] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨v, hv, rfl⟩

theorem IsInvariantUnder.symm_mem {U : Fin h → V ≃ₗᵢ[ℂ] V} {Y : Submodule ℂ V}
    (hY : IsInvariantUnder U Y) (j : Fin h) {y : V} (hy : y ∈ Y) : (U j).symm y ∈ Y := by
  obtain ⟨v, hv, rfl⟩ := hY.exists_preimage j hy
  simpa using hv

theorem IsInvariantUnder.orthogonal {U : Fin h → V ≃ₗᵢ[ℂ] V} {Y : Submodule ℂ V}
    (hY : IsInvariantUnder U Y) : IsInvariantUnder U Yᗮ := by
  intro j v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  obtain ⟨u', hu', rfl⟩ := hY.exists_preimage j hu
  rw [LinearIsometryEquiv.inner_map_map]
  exact hv u' hu'

omit [FiniteDimensional ℂ V] in
theorem IsInvariantUnder.inf {U : Fin h → V ≃ₗᵢ[ℂ] V} {Y Y' : Submodule ℂ V}
    (hY : IsInvariantUnder U Y) (hY' : IsInvariantUnder U Y') : IsInvariantUnder U (Y ⊓ Y') :=
  fun j v hv => ⟨hY j v hv.1, hY' j v hv.2⟩

omit [FiniteDimensional ℂ V] in
theorem IsInvariantUnder.sup {U : Fin h → V ≃ₗᵢ[ℂ] V} {Y Y' : Submodule ℂ V}
    (hY : IsInvariantUnder U Y) (hY' : IsInvariantUnder U Y') : IsInvariantUnder U (Y ⊔ Y') := by
  intro j v hv
  obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact Submodule.add_mem_sup (hY j y hy) (hY' j y' hy')

omit [FiniteDimensional ℂ V] in
theorem isInvariantUnder_bot (U : Fin h → V ≃ₗᵢ[ℂ] V) : IsInvariantUnder U ⊥ := by
  intro j v hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, map_zero]

omit [FiniteDimensional ℂ V] in
theorem isInvariantUnder_top (U : Fin h → V ≃ₗᵢ[ℂ] V) : IsInvariantUnder U ⊤ :=
  fun _ _ _ => Submodule.mem_top

theorem starProjection_eq_of_mem (K : Submodule ℂ V) {u v : V} (hv : v ∈ K)
    (hvo : ∀ w ∈ K, inner ℂ (u - v) w = 0) : projectionOnto K u = v :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv hvo

theorem sub_projectionOnto_mem_orthogonal (K : Submodule ℂ V) (v : V) :
    v - projectionOnto K v ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [inner_eq_zero_symm]
  exact inner_sub_projectionOnto_eq_zero K v hu

theorem IsInvariantUnder.isCommuting_projectionOnto {U : Fin h → V ≃ₗᵢ[ℂ] V} {Y : Submodule ℂ V}
    (hY : IsInvariantUnder U Y) : IsCommuting U (projectionOnto Y) := by
  intro j v
  symm
  refine starProjection_eq_of_mem Y (hY j _ (projectionOnto_apply_mem Y v)) fun w hw => ?_
  rw [← map_sub]
  have hm : U j (v - projectionOnto Y v) ∈ Yᗮ :=
    hY.orthogonal j _ (sub_projectionOnto_mem_orthogonal Y v)
  rw [Submodule.mem_orthogonal] at hm
  rw [inner_eq_zero_symm]
  exact hm w hw

theorem projectionOnto_map_isometry (A : V ≃ₗᵢ[ℂ] V) (K : Submodule ℂ V) (v : V) :
    projectionOnto (K.map A.toLinearEquiv.toLinearMap) v = A (projectionOnto K (A.symm v)) := by
  refine starProjection_eq_of_mem _ ⟨_, projectionOnto_apply_mem K _, rfl⟩ fun w hw => ?_
  obtain ⟨w', hw', rfl⟩ := hw
  have e : v - A (projectionOnto K (A.symm v)) = A (A.symm v - projectionOnto K (A.symm v)) := by
    rw [map_sub, A.apply_symm_apply]
  rw [e]
  change inner ℂ (A (A.symm v - projectionOnto K (A.symm v))) (A w') = 0
  rw [LinearIsometryEquiv.inner_map_map]
  exact inner_sub_projectionOnto_eq_zero K _ hw'

theorem hilbertSchmidtNormSq_commutator_projectionOnto (A : V ≃ₗᵢ[ℂ] V) (K : Submodule ℂ V) :
    hilbertSchmidtNormSq (commutator A (projectionOnto K)) ≤
      subspaceDistance K (K.map A.toLinearEquiv.toLinearMap) := by
  have e : commutator A (projectionOnto K) ∘ₗ A.symm.toLinearEquiv.toLinearMap =
      projectionOnto (K.map A.toLinearEquiv.toLinearMap) - projectionOnto K := by
    refine LinearMap.ext fun v => ?_
    simp only [commutator, LinearMap.comp_apply, LinearMap.sub_apply]
    rw [projectionOnto_map_isometry]
    simp
  rw [← hilbertSchmidtNormSq_comp_isometryEquiv A.symm, e, subspaceDistance_comm]
  exact hilbertSchmidtNormSq_projectionOnto_sub_le _ _

omit [FiniteDimensional ℂ V] in
theorem mapDefect_map {U : Fin h → V ≃ₗᵢ[ℂ] V} (g : V ≃ₗ[ℂ] V)
    (hg : ∀ j v, U j (g v) = g (U j v)) (W : Submodule ℂ V) :
    mapDefect U (W.map (g : V →ₗ[ℂ] V)) = mapDefect U W := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (W.map (g : V →ₗ[ℂ] V)).map (U j).toLinearEquiv.toLinearMap =
      (W.map (U j).toLinearEquiv.toLinearMap).map (g : V →ₗ[ℂ] V) := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    exact LinearMap.ext fun v => hg j v
  rw [e, subspaceDistance_map]

def commutant (U : Fin h → V ≃ₗᵢ[ℂ] V) : Submodule ℂ (V →ₗ[ℂ] V) where
  carrier := {T | IsCommuting U T}
  add_mem' {S T} hS hT j v := by
    simp only [Set.mem_ofPred_eq] at hS hT
    simp [hS j v, hT j v]
  zero_mem' j v := by simp
  smul_mem' c T hT j v := by
    simp only [Set.mem_ofPred_eq] at hT
    simp [hT j v]

omit [FiniteDimensional ℂ V] in
theorem mem_commutant {U : Fin h → V ≃ₗᵢ[ℂ] V} {T : V →ₗ[ℂ] V} :
    T ∈ commutant U ↔ IsCommuting U T := Iff.rfl

omit [FiniteDimensional ℂ V] in
theorem isCommuting_id (U : Fin h → V ≃ₗᵢ[ℂ] V) : IsCommuting U LinearMap.id :=
  fun _ _ => rfl

omit [FiniteDimensional ℂ V] in
theorem IsCommuting.comp {U : Fin h → V ≃ₗᵢ[ℂ] V} {S T : V →ₗ[ℂ] V} (hS : IsCommuting U S)
    (hT : IsCommuting U T) : IsCommuting U (S ∘ₗ T) := fun j v => by
  simp only [LinearMap.comp_apply]
  rw [hS j, hT j]

omit [FiniteDimensional ℂ V] in
theorem IsCommuting.symm_apply {U : Fin h → V ≃ₗᵢ[ℂ] V} {T : V →ₗ[ℂ] V}
    (hT : IsCommuting U T) (j : Fin h) (v : V) : (U j).symm (T v) = T ((U j).symm v) := by
  apply (U j).injective
  rw [LinearIsometryEquiv.apply_symm_apply, hT j, LinearIsometryEquiv.apply_symm_apply]

theorem IsCommuting.adjoint {U : Fin h → V ≃ₗᵢ[ℂ] V} {T : V →ₗ[ℂ] V} (hT : IsCommuting U T) :
    IsCommuting U (LinearMap.adjoint T) := by
  intro j v
  refine ext_inner_left ℂ fun w => ?_
  rw [LinearMap.adjoint_inner_right]
  have e1 : inner ℂ w (U j (LinearMap.adjoint T v)) =
      inner ℂ ((U j).symm w) (LinearMap.adjoint T v) := by
    conv_lhs => rw [← (U j).apply_symm_apply w]
    rw [LinearIsometryEquiv.inner_map_map]
  rw [e1, LinearMap.adjoint_inner_right, ← hT.symm_apply j w]
  conv_rhs => rw [← (U j).apply_symm_apply (T w)]
  rw [LinearIsometryEquiv.inner_map_map]

theorem hilbertSchmidtNormSq_eq_zero {T : V →ₗ[ℂ] V} (hT : hilbertSchmidtNormSq T = 0) :
    T = 0 := by
  have h0 : ∀ i, T (stdOrthonormalBasis ℂ V i) = 0 := by
    intro i
    have hle := Finset.single_le_sum (fun k _ => sq_nonneg ‖T (stdOrthonormalBasis ℂ V k)‖)
      (Finset.mem_univ i)
    rw [← hilbertSchmidtNormSq, hT] at hle
    have : ‖T (stdOrthonormalBasis ℂ V i)‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    simpa using this
  exact (stdOrthonormalBasis ℂ V).toBasis.ext fun i => by
    rw [OrthonormalBasis.coe_toBasis, h0 i, LinearMap.zero_apply]

theorem exists_commutant_orthogonal (U : Fin h → V ≃ₗᵢ[ℂ] V) (T : V →ₗ[ℂ] V) :
    ∃ Z, IsCommuting U Z ∧ ∀ X, IsCommuting U X → hilbertSchmidtInner X (T - Z) = 0 := by
  obtain ⟨Z, hZ, hZo⟩ := exists_inner_sub_eq_zero (commutant U) T
  refine ⟨Z, hZ, fun X hX => ?_⟩
  have h := hZo X hX
  rw [inner_hilbertSchmidtEmbedding] at h
  exact h

theorem commutant_orthogonal_unique {U : Fin h → V ≃ₗᵢ[ℂ] V} {T Z Z' : V →ₗ[ℂ] V}
    (hZ : IsCommuting U Z) (hZo : ∀ X, IsCommuting U X → hilbertSchmidtInner X (T - Z) = 0)
    (hZ' : IsCommuting U Z') (hZo' : ∀ X, IsCommuting U X → hilbertSchmidtInner X (T - Z') = 0) :
    Z = Z' := by
  have hc : IsCommuting U (Z' - Z) := fun j v => by
    simp only [LinearMap.sub_apply, map_sub, hZ j v, hZ' j v]
  have e : Z' - Z = (T - Z) - (T - Z') := by abel
  have h0 : hilbertSchmidtInner (Z' - Z) (Z' - Z) = 0 := by
    rw [e, hilbertSchmidtInner_sub_right, ← e, hZo _ hc, hZo' _ hc, sub_zero]
  rw [hilbertSchmidtInner_self] at h0
  have := hilbertSchmidtNormSq_eq_zero (by exact_mod_cast h0)
  exact (sub_eq_zero.1 this).symm

theorem hilbertSchmidtInner_adjoint_right (X Y : V →ₗ[ℂ] V) :
    hilbertSchmidtInner X (LinearMap.adjoint Y) = hilbertSchmidtInner Y (LinearMap.adjoint X) := by
  rw [← hilbertSchmidtInner_adjoint Y (LinearMap.adjoint X), LinearMap.adjoint_adjoint]

theorem commutant_orthogonal_adjoint {U : Fin h → V ≃ₗᵢ[ℂ] V} {T Z : V →ₗ[ℂ] V}
    (hT : LinearMap.adjoint T = T) (hZ : IsCommuting U Z)
    (hZo : ∀ X, IsCommuting U X → hilbertSchmidtInner X (T - Z) = 0) :
    LinearMap.adjoint Z = Z := by
  refine commutant_orthogonal_unique hZ.adjoint (fun X hX => ?_) hZ hZo
  have e : T - LinearMap.adjoint Z = LinearMap.adjoint (T - Z) := by
    rw [map_sub, hT]
  rw [e, hilbertSchmidtInner_adjoint_right, ← hilbertSchmidtInner_conj, hZo _ hX.adjoint,
    map_zero]

end B0139
