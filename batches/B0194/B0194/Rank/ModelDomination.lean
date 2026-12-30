module

public import B0194.Rank.ModelRepresentation

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra

universe u

variable {G : Type u} {k D : Type*} [Group G] [Field k] [DivisionRing D]
  {m n N : ℕ} (A : Mat (MonoidAlgebra k G) m n)

omit [Group G] in
theorem modelMatrix_one :
    modelMatrix (fun _ => (1 : Mat k 1 1)) A =
      (A.map augmentation).submatrix (Equiv.prodUnique _ _) (Equiv.prodUnique _ _) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [modelMatrix, Matrix.one_apply, Subsingleton.elim x y, augmentation]

theorem DominatesModelLimits.augmentation_le {r : (m n : ℕ) → Mat (MonoidAlgebra k G) m n → ℝ}
    (h : DominatesModelLimits k G r) : (augRank A : ℝ) ≤ r m n A := by
  let ω : Ultrafilter G := pure 1
  let σ : G → G → Mat k 1 1 := fun _ _ => 1
  have hs : IsMatrixModel ω (fun _ => 1) σ := by
    refine ⟨fun _ => Nat.zero_lt_one, fun _ => rfl, fun g h => ?_⟩
    simp [σ]
  refine h G ω _ σ hs m n A _ ?_
  have he : (modelMatrix (σ 1) A).rank = augRank A := by
    unfold σ augRank
    rw [modelMatrix_one, Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    exact rowRank_submatrix_equiv _ _ _
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => by
    change _ = ((modelMatrix (σ 1) A).rank : ℝ) / ↑(1 : ℕ)
    rw [he, Nat.cast_one, div_one])

theorem modelMatrix_rank_le (φ : MonoidAlgebra k G →+* D)
    (h : ∀ l p (B : Mat (MonoidAlgebra k G) l p), (augRank B : ℝ) ≤ rowRank (B.map φ))
    (σ : G → Mat k N N) : ((modelMatrix σ A).rank : ℝ) ≤ rowRank (twistedModel φ σ A) := by
  let B := modelExpansion σ A
  have hl := h _ _ (B.submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
  rw [augRank, Matrix.rank_eq_finrank_span_row] at hl
  change (rowRank ((B.map augmentation).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) :
    ℝ) ≤ rowRank ((B.map φ).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) at hl
  unfold B at hl
  rw [rowRank_submatrix_equiv, rowRank_submatrix_equiv, modelExpansion_augmentation,
    modelExpansion_map] at hl
  rw [Matrix.rank_eq_finrank_span_row]
  exact hl

theorem dominatesModelLimits_of_twisted_limit (φ : MonoidAlgebra k G →+* D)
    (h : ∀ l p (B : Mat (MonoidAlgebra k G) l p), (augRank B : ℝ) ≤ rowRank (B.map φ))
    (ht : ∀ (I : Type u) (ω : Ultrafilter I) (s : I → ℕ)
      (σ : ∀ i, G → Mat k (s i) (s i)), IsMatrixModel ω s σ →
      ∀ m n (A : Mat (MonoidAlgebra k G) m n),
        Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / s i) ω
          (𝓝 (rowRank (A.map φ) : ℝ))) :
    DominatesModelLimits k G (fun _ _ B => (rowRank (B.map φ) : ℝ)) := by
  intro I ω s σ hs m n B L hL
  exact le_of_tendsto_of_tendsto' hL (ht I ω s σ hs m n B) fun i =>
    div_le_div_of_nonneg_right (modelMatrix_rank_le B φ h (σ i)) (by positivity)

end B0194
