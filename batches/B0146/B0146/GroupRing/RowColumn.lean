module

public import B0080.Rank.Regular
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace B0146

open MonoidAlgebra B0080

noncomputable section

theorem rank_regularMatrix_of_row_column {k Q Y : Type*} [Field k] [Group Q] [Fintype Q]
    [DecidableEq Q] [Fintype Y] [DecidableEq Y] {α β : Y} (hαβ : α ≠ β)
    (N : Matrix Y Y (MonoidAlgebra k Q)) (h0 : ∀ r c, r ≠ α → c ≠ α → N r c = 0)
    (h1 : N α β = 1) (h2 : N β α = 1) :
    (regularMatrix N).rank = 2 * Fintype.card Q := by
  apply le_antisymm
  · let U : Matrix Y (Fin 2) (MonoidAlgebra k Q) := Matrix.of fun r t =>
      if t = 0 then (if r = α then 1 else 0) else (if r = α then 0 else N r α)
    let V : Matrix (Fin 2) Y (MonoidAlgebra k Q) := Matrix.of fun t c =>
      if t = 0 then N α c else (if c = α then 1 else 0)
    have hUV : N = U * V := by
      ext r c
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [U, V, Matrix.of_apply]
      by_cases hr : r = α
      · subst hr
        simp
      · by_cases hc : c = α
        · subst hc
          simp [hr]
        · simp [hr, hc, h0 r c hr hc]
    rw [hUV, regularMatrix_mul]
    calc _ ≤ (regularMatrix V).rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin 2 × Q) := Matrix.rank_le_card_height _
      _ = 2 * Fintype.card Q := by rw [Fintype.card_prod, Fintype.card_fin]
  · let f : Fin 2 → Y := ![α, β]
    have hββ : N β β = 0 := h0 β β (Ne.symm hαβ) (Ne.symm hαβ)
    have hsub : N.submatrix f f = !![N α α, 1; 1, 0] := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [f, h1, h2, hββ]
    have hmul : N.submatrix f f * !![0, 1; 1, -N α α] = 1 := by
      rw [hsub, Matrix.mul_fin_two, Matrix.one_fin_two]
      simp
    have e1 := rank_regularMatrix_of_mul_eq_one hmul
    rw [Fintype.card_fin] at e1
    rw [← e1]
    have e2 : regularMatrix (N.submatrix f f) =
        (regularMatrix N).submatrix (fun x => (f x.1, x.2)) (fun x => (f x.1, x.2)) := by
      ext ⟨i, x⟩ ⟨j, y⟩
      rfl
    rw [e2]
    exact Matrix.rank_submatrix_le _ _ _

end

end B0146
