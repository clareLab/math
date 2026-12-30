module

public import B0194.Rank.DivisionCoefficient

@[expose] public noncomputable section

namespace B0194

open Module Matrix

variable {G E D : Type*} [Group G] [DivisionRing E] [DivisionRing D] {n : ℕ}

theorem rowRank_isUnit {A : Mat D n n} (ha : IsUnit A) : rowRank A = n := by
  obtain ⟨B, hb, _⟩ := isUnit_iff_exists.mp ha
  have hl := (rowRank_mul_le A B).1
  rw [hb, rowRank_one, Fintype.card_fin] at hl
  refine le_antisymm ?_ hl
  simpa only [rowRank, finrank_pi, Fintype.card_fin] using
    (Submodule.span D (Set.range A)).finrank_le

theorem isUnit_of_le_rowRank {A : Mat D n n} (h : n ≤ rowRank A) : IsUnit A := by
  let f := A.toLinearMapRight'
  have he : finrank D (LinearMap.range f) = rowRank A := (rowRank_eq_range A).symm
  have hd := f.finrank_range_add_finrank_ker
  rw [he, finrank_pi, Fintype.card_fin] at hd
  have hk : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hi := LinearMap.ker_eq_bot.mp hk
  have hs := LinearMap.injective_iff_surjective.mp hi
  let e := LinearEquiv.ofBijective f ⟨hi, hs⟩
  let B := e.symm.toLinearMap.toMatrixRight'
  have hb : B.toLinearMapRight' = e.symm.toLinearMap :=
    LinearMap.toMatrixRight'.symm_apply_apply _
  refine isUnit_iff_exists.mpr ⟨B, ?_, ?_⟩
  · apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul, hb, Matrix.toLinearMapRight'_one]
    exact LinearMap.ext fun v => e.symm_apply_apply v
  · apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul, hb, Matrix.toLinearMapRight'_one]
    exact LinearMap.ext fun v => e.apply_symm_apply v

theorem IsHughesFree.isUnit_divisionSum {φ : MonoidAlgebra E G →+* D}
    (hf : IsHughesFree E G D φ) (hl : LocallyIndicable G)
    {T : Finset G} (ht : T.Nonempty) (A : G → Mat E n n) (ha : ∀ g ∈ T, IsUnit (A g)) :
    IsUnit (divisionSum φ T A) := by
  obtain ⟨g, hg, he⟩ := hl.exists_coefficient T ht
  exact isUnit_of_le_rowRank ((rowRank_isUnit (ha g hg)).symm.le.trans (he E D φ hf n n A))

end B0194
