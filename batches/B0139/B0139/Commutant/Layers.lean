module

public import B0139.Commutant.Restrict

@[expose] public section

namespace B0139

open Module Finset LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

theorem projectionOnto_orthogonal_eq_zero {Y : Submodule ℂ V} {v : V} (hv : v ∈ Y) :
    projectionOnto Yᗮ v = 0 := by
  have h1 : projectionOnto Yᗮ v ∈ Yᗮ := projectionOnto_apply_mem _ v
  have h2 := inner_sub_projectionOnto_eq_zero Yᗮ v h1
  have h3 : inner ℂ v (projectionOnto Yᗮ v) = 0 :=
    Submodule.inner_right_of_mem_orthogonal hv h1
  rw [inner_sub_left, h3, zero_sub, neg_eq_zero] at h2
  exact inner_self_eq_zero.1 h2

theorem sub_projectionOnto_orthogonal_mem {Y : Submodule ℂ V} (v : V) :
    v - projectionOnto Yᗮ v ∈ Y := by
  have := sub_projectionOnto_mem_orthogonal Yᗮ v
  rwa [Submodule.orthogonal_orthogonal] at this

theorem finrank_eq_map_add_inf (Y W : Submodule ℂ V) :
    finrank ℂ W = finrank ℂ ↥(W.map (projectionOnto Yᗮ)) + finrank ℂ ↥(W ⊓ Y) := by
  have h := LinearMap.finrank_range_add_finrank_ker (projectionOnto Yᗮ ∘ₗ W.subtype)
  have hr : LinearMap.range (projectionOnto Yᗮ ∘ₗ W.subtype) = W.map (projectionOnto Yᗮ) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : LinearMap.ker (projectionOnto Yᗮ ∘ₗ W.subtype) =
      (LinearMap.ker (projectionOnto Yᗮ)).comap W.subtype := LinearMap.ker_comp _ _
  have hker : LinearMap.ker (projectionOnto Yᗮ) = Y := by
    ext v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv
      have := sub_projectionOnto_orthogonal_mem (Y := Y) v
      rwa [hv, sub_zero] at this
    · exact projectionOnto_orthogonal_eq_zero
  have hfk : finrank ℂ ↥(LinearMap.ker (projectionOnto Yᗮ ∘ₗ W.subtype)) =
      finrank ℂ ↥(W ⊓ Y) := by
    rw [hk, hker, ← finrank_map_subtype W, Submodule.map_comap_subtype]
  rw [hr, hfk] at h
  exact h.symm

theorem map_projectionOnto_le {Y R W : Submodule ℂ V} (hYR : Y ≤ R) (hWR : W ≤ R) :
    W.map (projectionOnto Yᗮ) ≤ Yᗮ ⊓ R := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨projectionOnto_apply_mem _ w, ?_⟩
  have h1 := sub_projectionOnto_orthogonal_mem (Y := Y) w
  have h2 : projectionOnto Yᗮ w = w - (w - projectionOnto Yᗮ w) := by abel
  rw [h2]
  exact R.sub_mem (hWR hw) (hYR h1)

theorem finrank_inf_sup_layers {Y Y'' W : Submodule ℂ V} (hY'' : Y'' ≤ Yᗮ) :
    finrank ℂ ↥(W ⊓ (Y ⊔ Y'')) =
      finrank ℂ ↥(W ⊓ Y) + finrank ℂ ↥(W.map (projectionOnto Yᗮ) ⊓ Y'') := by
  have h := finrank_eq_map_add_inf Y (W ⊓ (Y ⊔ Y''))
  have e1 : W ⊓ (Y ⊔ Y'') ⊓ Y = W ⊓ Y := by
    rw [inf_assoc, inf_eq_right.2 (le_sup_left : Y ≤ Y ⊔ Y'')]
  have e2 : (W ⊓ (Y ⊔ Y'')).map (projectionOnto Yᗮ) = W.map (projectionOnto Yᗮ) ⊓ Y'' := by
    apply le_antisymm
    · rintro _ ⟨w, ⟨hw, hwY⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      obtain ⟨y, hy, y'', hy'', rfl⟩ := Submodule.mem_sup.1 hwY
      rw [map_add, projectionOnto_orthogonal_eq_zero hy, zero_add,
        projectionOnto_eq_self _ (hY'' hy'')]
      exact hy''
    · rintro _ ⟨⟨w, hw, rfl⟩, hw''⟩
      refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      have hs : w = (w - projectionOnto Yᗮ w) + projectionOnto Yᗮ w := by abel
      rw [hs]
      exact Submodule.add_mem_sup (sub_projectionOnto_orthogonal_mem w) hw''
  rw [e1, e2] at h
  rw [h, add_comm]

theorem finrank_sup_orthogonal {Y Y'' : Submodule ℂ V} (hY'' : Y'' ≤ Yᗮ) :
    finrank ℂ ↥(Y ⊔ Y'') = finrank ℂ Y + finrank ℂ Y'' := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq Y Y''
  have hinf : Y ⊓ Y'' = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.1
      (Submodule.inner_right_of_mem_orthogonal hv.1 (hY'' hv.2))
  rw [hinf, finrank_bot, add_zero] at h
  exact h

omit [FiniteDimensional ℂ V] in
theorem subspaceDistance_isometry (A : V ≃ₗᵢ[ℂ] V) (X : Submodule ℂ V) :
    subspaceDistance X (X.map A.toLinearEquiv.toLinearMap) =
      2 * finrank ℂ X - 2 * finrank ℂ ↥(X ⊓ X.map A.toLinearEquiv.toLinearMap) := by
  rw [subspaceDistance, finrank_map_isometry]
  ring

theorem mapDefect_layers {U : Fin h → V ≃ₗᵢ[ℂ] V} {Y : Submodule ℂ V}
    (hY : IsInvariantUnder U Y) (W : Submodule ℂ V) :
    mapDefect U (W ⊓ Y) + mapDefect U (W.map (projectionOnto Yᗮ)) ≤ mapDefect U W := by
  rw [mapDefect, mapDefect, mapDefect, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  set u := (U j).toLinearEquiv.toLinearMap
  set P := projectionOnto Yᗮ
  set A := W ⊓ W.map u
  have hA := finrank_eq_map_add_inf Y A
  have h1 : A ⊓ Y ≤ (W ⊓ Y) ⊓ (W ⊓ Y).map u := by
    rintro x ⟨⟨hxW, w', hw', rfl⟩, hxY⟩
    refine ⟨⟨hxW, hxY⟩, w', ⟨hw', ?_⟩, rfl⟩
    have := hY.symm_mem j hxY
    simpa [u] using this
  have h2 : A.map P ≤ W.map P ⊓ (W.map P).map u := by
    rintro _ ⟨x, ⟨hxW, w', hw', rfl⟩, rfl⟩
    refine ⟨⟨_, hxW, rfl⟩, P w', ⟨w', hw', rfl⟩, ?_⟩
    exact (hY.orthogonal.isCommuting_projectionOnto j w')
  have hW := finrank_eq_map_add_inf Y W
  have f1 := Submodule.finrank_mono h1
  have f2 := Submodule.finrank_mono h2
  rw [subspaceDistance_isometry, subspaceDistance_isometry, subspaceDistance_isometry]
  have f1' : (finrank ℂ ↥(A ⊓ Y) : ℝ) ≤ finrank ℂ ↥((W ⊓ Y) ⊓ (W ⊓ Y).map u) := by
    exact_mod_cast f1
  have f2' : (finrank ℂ ↥(A.map P) : ℝ) ≤ finrank ℂ ↥(W.map P ⊓ (W.map P).map u) := by
    exact_mod_cast f2
  have hA' : (finrank ℂ A : ℝ) = finrank ℂ ↥(A.map P) + finrank ℂ ↥(A ⊓ Y) := by
    exact_mod_cast hA
  have hW' : (finrank ℂ W : ℝ) = finrank ℂ ↥(W.map P) + finrank ℂ ↥(W ⊓ Y) := by
    exact_mod_cast hW
  linarith

theorem exists_top_subspace (U : Fin h → V ≃ₗᵢ[ℂ] V) (W R : Submodule ℂ V)
    (hR : IsInvariantUnder U R) (hR0 : R ≠ ⊥) :
    ∃ Y, IsInvariantUnder U Y ∧ Y ≤ R ∧ Y ≠ ⊥ ∧ ∀ Y', IsInvariantUnder U Y' → Y' ≤ R →
      Y' ≠ ⊥ → finrank ℂ ↥(W ⊓ Y') * finrank ℂ Y ≤ finrank ℂ ↥(W ⊓ Y) * finrank ℂ Y' := by
  classical
  set N := finrank ℂ V
  set P := ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter fun ab : ℕ × ℕ =>
    ∃ Y, IsInvariantUnder U Y ∧ Y ≤ R ∧ Y ≠ ⊥ ∧ finrank ℂ ↥(W ⊓ Y) = ab.1 ∧ finrank ℂ Y = ab.2
  have hmem : ∀ Y, IsInvariantUnder U Y → Y ≤ R → Y ≠ ⊥ →
      (finrank ℂ ↥(W ⊓ Y), finrank ℂ Y) ∈ P := by
    intro Y hY hYR hY0
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 ?_,
      Finset.mem_range.2 ?_⟩, Y, hY, hYR, hY0, rfl, rfl⟩
    · exact Nat.lt_succ_of_le (Submodule.finrank_le _)
    · exact Nat.lt_succ_of_le (Submodule.finrank_le _)
  obtain ⟨ab, hab, hmax⟩ := Finset.exists_max_image P
    (fun ab : ℕ × ℕ => (ab.1 : ℝ) / ab.2) ⟨_, hmem R hR le_rfl hR0⟩
  obtain ⟨Y, hY, hYR, hY0, h1, h2⟩ := (Finset.mem_filter.1 hab).2
  refine ⟨Y, hY, hYR, hY0, fun Y' hY' hY'R hY'0 => ?_⟩
  have hle := hmax _ (hmem Y' hY' hY'R hY'0)
  rw [← h1, ← h2] at hle
  have hp : 0 < finrank ℂ Y := Nat.pos_of_ne_zero fun h0 => hY0 (Submodule.finrank_eq_zero.1 h0)
  have hp' : 0 < finrank ℂ Y' :=
    Nat.pos_of_ne_zero fun h0 => hY'0 (Submodule.finrank_eq_zero.1 h0)
  have hp1 : (0 : ℝ) < finrank ℂ Y := by exact_mod_cast hp
  have hp2 : (0 : ℝ) < finrank ℂ Y' := by exact_mod_cast hp'
  rw [div_le_div_iff₀ hp2 hp1] at hle
  exact_mod_cast hle

end B0139
