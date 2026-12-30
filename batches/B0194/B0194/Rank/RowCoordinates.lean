module

public import B0194.Rank.DivisionRank
public import B0194.Rank.SeparatingCoordinates

@[expose] public noncomputable section

namespace B0194

open Module Matrix

variable {E : Type*} [DivisionRing E] {m n : ℕ}

theorem exists_column_selection (A : Mat E m n) :
    ∃ (r : ℕ) (p : Fin r → Fin n) (B : Mat E r m),
      r = rowRank A ∧ (B * A).submatrix id p = 1 := by
  let V := LinearMap.range A.vecMulLinear
  obtain ⟨T, ht, hs⟩ := exists_separating_coordinates V
  let r := Fintype.card T
  let p : Fin r → Fin n := fun i => ((Fintype.equivFin T).symm i).val
  let L : V →ₗ[E] (Fin r → E) :=
    { toFun := fun v i => v.val (p i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v hv => Subtype.ext (hs v v.property ?_)
    intro i hi
    have hh := congrFun hv (Fintype.equivFin T ⟨i, hi⟩)
    simpa [L, p] using hh
  have he : finrank E V = r := by
    have hl := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Fintype.card_fin] at hl
    exact le_antisymm hl (by simpa [r] using ht)
  have he' : finrank E V = finrank E (Fin r → E) := by
    rw [Module.finrank_pi, Fintype.card_fin, he]
  have hu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he').mp hi
  have hb (i : Fin r) : ∃ v : Fin m → E, ∀ j, (v ᵥ* A) (p j) = (1 : Mat E r r) i j := by
    obtain ⟨⟨v, w, hw⟩, hv⟩ := hu ((1 : Mat E r r) i)
    subst v
    exact ⟨w, fun j => congrFun hv j⟩
  choose B hB using hb
  exact ⟨r, p, B, (he.symm.trans (rowRank_eq_range A).symm), Matrix.ext hB⟩

theorem exists_row_relations (A : Mat E m n) :
    ∃ (r : ℕ) (B : Mat E r m), B * A = 0 ∧ rowRank B = r ∧ rowRank A + r = m := by
  let K := LinearMap.ker A.vecMulLinear
  let r := finrank E K
  let e := (finBasis E K).equivFun
  let f := K.subtype.comp e.symm.toLinearMap
  have hi : Function.Injective f := K.subtype_injective.comp e.symm.injective
  let B : Mat E r m := f.toMatrixRight'
  have he : B.vecMulLinear = f := LinearMap.toMatrixRight'.symm_apply_apply _
  refine ⟨r, B, ?_, ?_, ?_⟩
  · apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul, map_zero]
    apply LinearMap.ext
    intro x
    change A.vecMulLinear (B.vecMulLinear x) = 0
    rw [he]
    exact (e.symm x).property
  · rw [rowRank_eq_range, he, LinearMap.finrank_range_of_inj hi,
      Module.finrank_pi, Fintype.card_fin]
  · have hh := A.vecMulLinear.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at hh
    rw [rowRank_eq_range]
    exact hh

end B0194
