module

public import B0139.Commutant.Product

@[expose] public section

namespace B0139

open Module Finset LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

noncomputable def graphMap (X : V →ₗ[ℂ] V) : V →ₗ[ℂ] WithLp 2 (V × V) :=
  firstInclusion + secondInclusion ∘ₗ X

noncomputable def graph (X : V →ₗ[ℂ] V) : Submodule ℂ (WithLp 2 (V × V)) :=
  LinearMap.range (graphMap X)

omit [FiniteDimensional ℂ V] in
@[simp]
theorem firstProjection_graphMap (X : V →ₗ[ℂ] V) (v : V) :
    firstProjection (graphMap X v) = v := by
  simp [graphMap]

omit [FiniteDimensional ℂ V] in
@[simp]
theorem secondProjection_graphMap (X : V →ₗ[ℂ] V) (v : V) :
    secondProjection (graphMap X v) = X v := by
  simp [graphMap]

omit [FiniteDimensional ℂ V] in
theorem graphMap_injective (X : V →ₗ[ℂ] V) : Function.Injective (graphMap X) := fun u v huv => by
  have := congrArg firstProjection huv
  simpa using this

omit [FiniteDimensional ℂ V] in
theorem finrank_graph (X : V →ₗ[ℂ] V) : finrank ℂ (graph X) = finrank ℂ V :=
  LinearMap.finrank_range_of_inj (graphMap_injective X)

omit [FiniteDimensional ℂ V] in
theorem graph_inf_graph (X X' : V →ₗ[ℂ] V) :
    graph X ⊓ graph X' = (LinearMap.ker (X - X')).map (graphMap X) := by
  apply le_antisymm
  · rintro _ ⟨⟨v, rfl⟩, ⟨v', hv'⟩⟩
    have h1 := congrArg firstProjection hv'
    have h2 := congrArg secondProjection hv'
    simp only [firstProjection_graphMap, secondProjection_graphMap] at h1 h2
    subst h1
    refine ⟨v', ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, h2, sub_self]
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv
    refine ⟨⟨v, rfl⟩, v, ?_⟩
    apply eq_of_projections <;> simp [hv]

theorem subspaceDistance_graph (X X' : V →ₗ[ℂ] V) :
    subspaceDistance (graph X) (graph X') = 2 * finrank ℂ (LinearMap.range (X - X')) := by
  have hk : finrank ℂ ↥(graph X ⊓ graph X') = finrank ℂ (LinearMap.ker (X - X')) := by
    rw [graph_inf_graph]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (graphMap_injective X) _)).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (X - X')
  rw [subspaceDistance, hk, finrank_graph, finrank_graph]
  have : (finrank ℂ V : ℝ) = finrank ℂ (LinearMap.range (X - X')) +
      finrank ℂ (LinearMap.ker (X - X')) := by exact_mod_cast hrn.symm
  rw [this]
  ring

noncomputable def conjugate (A : V ≃ₗᵢ[ℂ] V) (X : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  A.toLinearEquiv.toLinearMap ∘ₗ X ∘ₗ A.symm.toLinearEquiv.toLinearMap

omit [FiniteDimensional ℂ V] in
theorem map_graph (A : V ≃ₗᵢ[ℂ] V) (X : V →ₗ[ℂ] V) :
    (graph X).map (diagonalIsometry A).toLinearEquiv.toLinearMap = graph (conjugate A X) := by
  have e : (diagonalIsometry A).toLinearEquiv.toLinearMap ∘ₗ graphMap X =
      graphMap (conjugate A X) ∘ₗ A.toLinearEquiv.toLinearMap := by
    refine LinearMap.ext fun v => eq_of_projections ?_ ?_
    · simp [firstProjection_diagonalIsometry]
    · simp [secondProjection_diagonalIsometry, conjugate]
  rw [graph, graph, ← LinearMap.range_comp, e, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.2 A.surjective

omit [FiniteDimensional ℂ V] in
theorem finrank_range_sub_conjugate (A : V ≃ₗᵢ[ℂ] V) (X : V →ₗ[ℂ] V) :
    finrank ℂ (LinearMap.range (X - conjugate A X)) =
      finrank ℂ (LinearMap.range (commutator A X)) := by
  have e : X - conjugate A X = -(commutator A X ∘ₗ A.symm.toLinearEquiv.toLinearMap) := by
    refine LinearMap.ext fun v => ?_
    simp [conjugate, commutator]
  rw [e, LinearMap.range_neg, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.2 A.symm.surjective

theorem mapDefect_graph (U : Fin h → V ≃ₗᵢ[ℂ] V) (X : V →ₗ[ℂ] V) :
    mapDefect (diagonalFamily U) (graph X) =
      2 * ∑ j, (finrank ℂ (LinearMap.range (commutator (U j) X)) : ℝ) := by
  rw [mapDefect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diagonalFamily, map_graph, subspaceDistance_graph, finrank_range_sub_conjugate]

omit [FiniteDimensional ℂ V] in
theorem isInvariantUnder_range_secondInclusion (U : Fin h → V ≃ₗᵢ[ℂ] V) :
    IsInvariantUnder (diagonalFamily U) (LinearMap.range secondInclusion) := by
  rintro j _ ⟨v, rfl⟩
  exact ⟨U j v, (diagonalIsometry_secondInclusion (U j) v).symm⟩

theorem exists_commuting_rank_le (U : Fin h → V ≃ₗᵢ[ℂ] V) {κ : ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (hG : HasSpectralGap U κ) (X : V →ₗ[ℂ] V) :
    ∃ Z, IsCommuting U Z ∧ κ * h * finrank ℂ (LinearMap.range (X - Z)) ≤
      4 * ∑ j, (finrank ℂ (LinearMap.range (commutator (U j) X)) : ℝ) := by
  classical
  set D := diagonalFamily U
  have hGD : HasSpectralGap D κ := hG.diagonal
  obtain ⟨Y, hY, -, hYd⟩ := (invariant_subspace_approximation D hh hκ hGD _ ⊤
    (isInvariantUnder_top D) rfl (graph X) le_top).2
  rw [mapDefect_graph] at hYd
  set K := Y ⊓ LinearMap.range secondInclusion
  have hK : IsInvariantUnder D K := hY.inf (isInvariantUnder_range_secondInclusion U)
  set Y0 := Kᗮ ⊓ Y
  have hY0 : IsInvariantUnder D Y0 := hK.orthogonal.inf hY
  have hKY : K ≤ Y := inf_le_left
  set φ : Y0 →ₗ[ℂ] V := firstProjection ∘ₗ Y0.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨y, hyK, hyY⟩ hy
    rw [LinearMap.mem_ker] at hy
    have hy' : firstProjection y = 0 := hy
    have hyS : y ∈ LinearMap.range secondInclusion := by
      refine ⟨secondProjection y, ?_⟩
      have := firstInclusion_add_secondInclusion y
      rw [hy', map_zero, zero_add] at this
      exact this
    have hyk : y ∈ K := ⟨hyY, hyS⟩
    rw [Submodule.mem_bot]
    apply Subtype.ext
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hyk hyK)
  set Dom := LinearMap.range φ
  set e0 := LinearEquiv.ofInjective φ hφ
  set Z : V →ₗ[ℂ] V := secondProjection ∘ₗ Y0.subtype ∘ₗ e0.symm.toLinearMap ∘ₗ projectionTo Dom
  have hZ0 : ∀ y : Y0, Z (firstProjection (y : WithLp 2 (V × V))) = secondProjection y := by
    intro y
    have hm : firstProjection (y : WithLp 2 (V × V)) ∈ Dom := ⟨y, rfl⟩
    have hp : projectionTo Dom (firstProjection (y : WithLp 2 (V × V))) = e0 y := by
      rw [show firstProjection (y : WithLp 2 (V × V)) = ((⟨_, hm⟩ : Dom) : V) from rfl,
        projectionTo_subtype]
      rfl
    simp only [Z, LinearMap.comp_apply, hp, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Submodule.coe_subtype]
  have hDom : IsInvariantUnder U Dom := by
    rintro j _ ⟨y, rfl⟩
    refine ⟨⟨D j y, hY0 j y y.2⟩, ?_⟩
    simp only [φ, LinearMap.comp_apply, Submodule.coe_subtype]
    exact firstProjection_diagonalIsometry (U j) y
  have hZP : ∀ v, Z (projectionOnto Dom v) = Z v := by
    intro v
    have : projectionTo Dom (projectionOnto Dom v) = projectionTo Dom v := by
      apply Subtype.ext
      rw [coe_projectionTo, coe_projectionTo, projectionOnto_idem]
    simp only [Z, LinearMap.comp_apply, this]
  have hZc : IsCommuting U Z := by
    intro j v
    have hPv : projectionOnto Dom v ∈ Dom := projectionOnto_apply_mem Dom v
    obtain ⟨y, hy⟩ := hPv
    have hUP := hDom.isCommuting_projectionOnto j v
    rw [← hZP v, ← hZP (U j v), ← hUP, ← hy]
    have e1 : U j (φ y) = firstProjection ((⟨D j y, hY0 j y y.2⟩ : Y0) : WithLp 2 (V × V)) :=
      (firstProjection_diagonalIsometry (U j) y).symm
    rw [e1, hZ0, show φ y = firstProjection (y : WithLp 2 (V × V)) from rfl, hZ0]
    exact secondProjection_diagonalIsometry (U j) y
  refine ⟨Z, hZc, ?_⟩
  have hY0Z : Y0 ≤ Y ⊓ graph Z := by
    intro y hy
    refine ⟨hy.2, firstProjection y, ?_⟩
    apply eq_of_projections
    · simp
    · rw [secondProjection_graphMap]
      exact hZ0 ⟨y, hy⟩
  have hdimY : finrank ℂ K + finrank ℂ Y0 = finrank ℂ Y :=
    Submodule.finrank_add_inf_finrank_orthogonal hKY
  have hdimY0 : finrank ℂ Y0 = finrank ℂ Dom := LinearEquiv.finrank_eq e0
  have hmapY : Y.map firstProjection ≤ Dom := by
    rintro _ ⟨y, hy, rfl⟩
    set k := projectionOnto K y
    have hk : k ∈ K := projectionOnto_apply_mem K y
    have hyk : y - k ∈ Y0 := ⟨sub_projectionOnto_mem_orthogonal K y, Y.sub_mem hy (hKY hk)⟩
    have hk0 : firstProjection k = 0 := by
      obtain ⟨v, hv⟩ := hk.2
      rw [← hv, firstProjection_secondInclusion]
    refine ⟨⟨y - k, hyk⟩, ?_⟩
    simp [φ, hk0]
  have hdimXY : finrank ℂ ↥(graph X ⊓ Y) ≤ finrank ℂ Dom := by
    set S := graph X ⊓ Y
    have hS : S ≤ (S.map firstProjection).map (graphMap X) := by
      intro s hs
      obtain ⟨v, rfl⟩ := hs.1
      exact ⟨v, ⟨_, hs, firstProjection_graphMap X v⟩, rfl⟩
    calc finrank ℂ S ≤ finrank ℂ ↥((S.map firstProjection).map (graphMap X)) :=
          Submodule.finrank_mono hS
      _ ≤ finrank ℂ ↥(S.map firstProjection) := Submodule.finrank_map_le _ _
      _ ≤ finrank ℂ ↥(Y.map firstProjection) :=
          Submodule.finrank_mono (Submodule.map_mono inf_le_right)
      _ ≤ finrank ℂ Dom := Submodule.finrank_mono hmapY
  have hdimYZ : finrank ℂ Y0 ≤ finrank ℂ ↥(Y ⊓ graph Z) := Submodule.finrank_mono hY0Z
  have hd1 : subspaceDistance Y (graph Z) ≤ subspaceDistance (graph X) Y := by
    rw [subspaceDistance, subspaceDistance, finrank_graph, finrank_graph]
    have a1 : (finrank ℂ K : ℝ) + finrank ℂ Y0 = finrank ℂ Y := by exact_mod_cast hdimY
    have a2 : (finrank ℂ Y0 : ℝ) = finrank ℂ Dom := by exact_mod_cast hdimY0
    have a3 : (finrank ℂ ↥(graph X ⊓ Y) : ℝ) ≤ finrank ℂ Dom := by exact_mod_cast hdimXY
    have a4 : (finrank ℂ Y0 : ℝ) ≤ finrank ℂ ↥(Y ⊓ graph Z) := by exact_mod_cast hdimYZ
    linarith
  have htri := subspaceDistance_triangle (graph X) Y (graph Z)
  rw [subspaceDistance_graph] at htri
  have hκh : 0 ≤ κ * h := by positivity
  have h3 : κ * h * (2 * (finrank ℂ (LinearMap.range (X - Z)) : ℝ)) ≤
      κ * h * (2 * subspaceDistance (graph X) Y) :=
    mul_le_mul_of_nonneg_left (by linarith) hκh
  linarith

end B0139
