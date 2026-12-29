module

public import B0183.ProP.FiniteRepresentation
public import B0183.ProP.ResidueComparison

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open Filter IsLocalRing Series Matrix

universe u v w

variable {k : Type u} [Field k] {X : Type w} {a c m q : ℕ}

theorem rank_matrixEvaluation_le (ψ : Series k X →+* Mat k m m) (F : Mat (Series k X) a c) :
    (matrixEvaluation ψ F).rank ≤ Module.finrank k (LinearMap.range (operatorMatrixMap
      (F.map (Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp ψ)))) := by
  let L : (Fin a → Fin m → k) →ₗ[k] (Fin a × Fin m → k) :=
    { toFun := fun x p => x p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let θ := Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp ψ
  let T := operatorMatrixMap (F.map θ)
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le L (LinearMap.range T))
  rintro _ ⟨z, rfl⟩
  let y := fun i j => z (i, j)
  refine Submodule.mem_map.mpr ⟨T y, LinearMap.mem_range_self T y, ?_⟩
  funext p
  change operatorMatrixMap (F.map θ) y p.1 p.2 = ((matrixEvaluation ψ F) *ᵥ z) p
  rw [operatorMatrixMap_apply, Finset.sum_apply]
  have he : ∀ f x, θ f x = ψ f *ᵥ x := fun _ _ => rfl
  simp only [Matrix.map_apply, he, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, y,
    matrixEvaluation, Matrix.of_apply]

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] [CharP k p] {R : Type u} [CommRing R] [IsDomain R]
  [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  (hp : (p : R) ∈ maximalIdeal R) (hG : IsProPGroup p G) (b : FreeProPBasis p G X)
  (φ : R →+* k)

theorem eventually_normalizedRank_of_minor (F : Mat (Series R X) a c)
    (ψ : Series k X →+* Mat k m m) (hψ : ∀ s, ψ (C s) = s • 1)
    (n : ℕ) (J : Finset X) (hn : ∀ f : Series k X,
      (∀ w : List X, w.length < n → (∀ x ∈ w, x ∈ J) → f.coeff w = 0) → ψ f = 0)
    (i : Fin q → Fin a × Fin m) (j : Fin q → Fin c × Fin m)
    (hd : ((matrixEvaluation ψ (F.map (mapRingHom φ))).submatrix i j).det ≠ 0) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)),
      (q : ℝ) ≤ normalizedRank (seriesMatrix hp hG b F) U * m := by
  let θ := Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp ψ
  have hc : ∀ s, θ (C s) = scalarEnd k (Fin m → k) s := by
    intro s
    apply LinearMap.ext
    intro z
    change Matrix.toLinAlgEquiv' (ψ (C s)) z = _
    rw [hψ, map_smul, Matrix.toLinAlgEquiv'_one, LinearMap.smul_apply, scalarEnd_apply]
    rfl
  have ht : ∀ f : Series k X,
      (∀ w : List X, w.length < n → (∀ x ∈ w, x ∈ J) → f.coeff w = 0) → θ f = 0 := by
    intro f hf
    rw [RingHom.comp_apply, hn f hf, map_zero]
  have h := (matrixEvaluation ψ (F.map (mapRingHom φ))).rank_submatrix_le i j
  rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at h
  filter_upwards [eventually_finrank_operatorMatrixMap_le hp hG b φ θ hc n J ht] with U hU
  have h' := h.trans (rank_matrixEvaluation_le ψ _)
  have he := hU F
  rw [Module.finrank_fin_fun] at he
  exact (Nat.cast_le.mpr h').trans he

omit [T2Space G] [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] in
theorem normalizedRank_submatrix_le (A : Mat (LocalizedGroupAlgebra G R) a c)
    (i : Fin m → Fin a) (j : Fin q → Fin c) (U : OpenNormalSubgroup G) :
    normalizedRank (A.submatrix i j) U ≤ normalizedRank A U := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  unfold normalizedRank
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  exact (quotientMatrix A U).rank_submatrix_le (Prod.map i id) (Prod.map j id)

end B0183
