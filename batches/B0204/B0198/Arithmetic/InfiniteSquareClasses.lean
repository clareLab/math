module

public import B0198.Arithmetic.SUnitSquares

public section

namespace B0198.Arithmetic

open NumberField InfinitePlace Completion Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
theorem infiniteSquareClasses (v : InfinitePlace K) :
    Nat.card (SquareClass v.Completion) ≤ if v.IsReal then 2 else 1 := by
  split
  · rename_i h
    let e := ringEquivRealOfIsReal h
    let q := squareProjection v.Completion
    have hs (x : v.Completion) (hx : 0 ≤ e x) : IsSquare x := by
      obtain ⟨y, hy⟩ := Real.isSquare_iff.mpr hx
      exact ⟨e.symm y, e.injective (by rw [map_mul, e.apply_symm_apply, hy])⟩
    let f (i : Bool) : SquareClass v.Completion := if i then q (-1) else q 1
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      rcases le_total 0 (e y.val) with hy | hy
      · refine ⟨false, (squareProjection_eq 1 y).mpr ?_⟩
        rw [one_mul]
        exact hs _ hy
      · refine ⟨true, (squareProjection_eq (-1) y).mpr ?_⟩
        apply hs
        simpa using hy
    simpa [Nat.card_eq_fintype_card (α := Bool)] using Nat.card_le_card_of_surjective f hf
  · rename_i h
    let e := ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp h)
    have he (x : SquareClass v.Completion) : x = 1 := by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      apply (squareClass_one_iff y).mpr
      obtain ⟨z, hz⟩ := Complex.isSquare (e y.val)
      exact ⟨e.symm z, e.injective (by rw [map_mul, e.apply_symm_apply, hz])⟩
    have : Subsingleton (SquareClass v.Completion) :=
      ⟨fun x y => (he x).trans (he y).symm⟩
    rw [Nat.card_unique]

theorem infiniteClasses_card (K : Type*) [Field K] [NumberField K] :
    Nat.card (∀ v : InfinitePlace K, SquareClass v.Completion) ≤ 2 ^ nrRealPlaces K := by
  have hf (v : InfinitePlace K) := finite_squareClass_infinite v
  rw [Nat.card_pi]
  refine (prod_le_prod (fun v _ => infiniteSquareClasses v)).trans ?_
  rw [← prod_filter, prod_const]
  exact le_of_eq (by rw [← Fintype.card_subtype])

end B0198.Arithmetic
