module

public import B0192.Sylvester.RestrictionRank
public import Mathlib.Data.Matrix.Block

public section

namespace B0192

open Matrix LinearMap

variable {I : Type*} [Fintype I] [DecidableEq I] {D : Type*} [DivisionRing D]
  {ι κ : I → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
  {μ : Type*} [Fintype μ]

omit [∀ i, Fintype (ι i)] [Fintype μ] in
theorem blockDiagonal'_mul_apply (W : ∀ i, Matrix (ι i) (κ i) D)
    (Z : Matrix (Σ i, κ i) μ D) (i : I) (a : ι i) (b : μ) :
    (blockDiagonal' W * Z) ⟨i, a⟩ b =
      (W i * Z.submatrix (Sigma.mk i) _root_.id) a b := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [Matrix.mul_apply, blockDiagonal'_apply_eq, submatrix_apply, id_eq]
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ => by rw [blockDiagonal'_apply_ne _ _ _ hj.symm, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

omit [∀ i, Fintype (ι i)] in
theorem range_blockDiagonal'_iff (X : Matrix (Σ i, ι i) μ D)
    (W : ∀ i, Matrix (ι i) (κ i) D) :
    range (mulVecRight X) ≤ range (mulVecRight (blockDiagonal' W)) ↔
      ∀ i, range (mulVecRight (X.submatrix (Sigma.mk i) _root_.id)) ≤
        range (mulVecRight (W i)) := by
  simp only [range_mulVecRight_le_iff]
  constructor
  · rintro ⟨Z, rfl⟩ i
    exact ⟨Z.submatrix (Sigma.mk i) _root_.id, Matrix.ext (blockDiagonal'_mul_apply W Z i)⟩
  · intro h
    choose Z hz using h
    let B : Matrix (Σ i, κ i) μ D := Matrix.of fun a b => Z a.1 a.2 b
    refine ⟨B, ?_⟩
    ext ⟨i, a⟩ b
    rw [blockDiagonal'_mul_apply]
    exact congrArg (fun M => M a b) (hz i)

theorem columnRank_blockDiagonal'_of_pivot [∀ i, DecidableEq (κ i)]
    (W : ∀ i, Matrix (ι i) (κ i) D) (r : ∀ i, κ i → ι i)
    (h : ∀ i, (W i).submatrix (r i) _root_.id = 1) :
    columnRank (blockDiagonal' W) = Fintype.card (Σ i, κ i) := by
  let f : (Σ i, κ i) → Σ i, ι i := fun x => ⟨x.1, r x.1 x.2⟩
  have he : (blockDiagonal' W).submatrix f _root_.id = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change blockDiagonal' W ⟨i, r i a⟩ ⟨j, b⟩ = _
    by_cases hij : i = j
    · subst j
      rw [blockDiagonal'_apply_eq]
      have hh : W i (r i a) b = (1 : Matrix (κ i) (κ i) D) a b :=
        congrArg (fun M => M a b) (h i)
      simp [hh, Matrix.one_apply]
    · rw [blockDiagonal'_apply_ne _ _ _ hij, Matrix.one_apply, ite_eq_right]
      exact fun he' => hij (congrArg Sigma.fst he')
  have hl := columnRank_submatrix_le (blockDiagonal' W) f _root_.id
  rw [he, columnRank_one] at hl
  exact le_antisymm (columnRank_le_card _) hl

end B0192
