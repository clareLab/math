module

public import B0099.Jordan.WeightSpaces
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace B0099

theorem nilpotent_centralizer_distance (F : Type*) [Field F] (q r : ℕ) (hq : 1 ≤ q)
    (hr : 1 ≤ r) :
    ∃ A B : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
      minpoly F A = Polynomial.X ^ (2 * q) ∧ (A * B - B * A).rank = r ∧
      (∀ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F, A * B' = B' * A →
        2 * r * (q ^ 2 / 4) ≤ (B - B').rank) ∧
      (r = 1 → ∀ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
        A * B' = B' * A → ((q * (q + 1) : ℕ) : ℝ) / 2 ≤ (B - B').rank) ∧
      (∃ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F, A * B' = B' * A ∧
        ((B - B').rank : ℝ) = ((r * q * (q + 1) : ℕ) : ℝ) / 2) ∧
      ∃ A' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F, A' * B = B * A' ∧
        (A - A').rank = r * q := by
  let e : JordanBasis r q ≃ Fin (r * q * (q + 1)) := Fintype.equivFinOfCardEq card_jordanBasis
  have key : ∀ (M : Matrix (JordanBasis r q) (JordanBasis r q) F)
      (X : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F),
      (M.submatrix e.symm e.symm - X).rank = (M - X.submatrix e e).rank := fun M X => by
    rw [← Matrix.rank_submatrix (_ - X) e e]
    congr 1
    ext i j
    simp
  have hsub : ∀ M : Matrix (JordanBasis r q) (JordanBasis r q) F,
      (M.submatrix e.symm e.symm).submatrix e e = M := fun M => by
    rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  have hcomm : ∀ (M : Matrix (JordanBasis r q) (JordanBasis r q) F)
      (X : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F),
      M.submatrix e.symm e.symm * X = X * M.submatrix e.symm e.symm →
        M * X.submatrix e e = X.submatrix e e * M := fun M X h => by
    have h2 := congrArg (fun Y => Y.submatrix e e) h
    rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e,
      hsub] at h2
    exact h2
  refine ⟨(jordanMatrix r q F).submatrix e.symm e.symm,
    (weightPreservingMatrix r q F).submatrix e.symm e.symm, ?_, ?_, fun B' hB' => ?_,
    fun hr1 B' hB' => ?_,
    ⟨(negOddBlockProjection r q F).submatrix e.symm e.symm, ?_, ?_⟩,
    ⟨(truncatedJordanMatrix r q F).submatrix e.symm e.symm, ?_, ?_⟩⟩
  · have h := minpoly.algEquiv_eq (Matrix.reindexAlgEquiv F F e) (jordanMatrix r q F)
    have he : Matrix.reindexAlgEquiv F F e (jordanMatrix r q F) =
        (jordanMatrix r q F).submatrix e.symm e.symm := by
      rw [Matrix.coe_reindexAlgEquiv]
      rfl
    rw [he, minpoly_jordanMatrix hr hq] at h
    exact h
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    exact (Matrix.rank_submatrix (jordanMatrix r q F * weightPreservingMatrix r q F -
      weightPreservingMatrix r q F * jordanMatrix r q F) e.symm e.symm).trans
        (rank_jordanMatrix_commutator hq)
  · rw [key]
    exact rank_weightPreservingMatrix_sub_ge (hcomm _ _ hB')
  · subst hr1
    rw [key]
    have h1 := rank_weightPreservingMatrix_sub_ge_of_one (hcomm _ _ hB')
    have h2 := two_mul_card_negativeWeight (r := 1) (q := q)
    rw [card_jordanBasis] at h2
    have h3 : q * (q + 1) = 2 * Fintype.card {x : JordanBasis 1 q // weight x < 0} := by
      rw [h2]
      ring
    rw [h3]
    have h4 := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast
    linarith
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, negOddBlockProjection_commute]
  · have h1 : ((weightPreservingMatrix r q F).submatrix e.symm e.symm -
        (negOddBlockProjection r q F).submatrix e.symm e.symm).rank =
          Fintype.card {x : JordanBasis r q // weight x < 0} :=
      (Matrix.rank_submatrix (weightPreservingMatrix r q F - negOddBlockProjection r q F) e.symm
        e.symm).trans rank_weightPreservingMatrix_sub_negOddBlockProjection
    rw [h1, ← card_jordanBasis, ← two_mul_card_negativeWeight]
    push_cast
    ring
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, truncatedJordanMatrix_commute]
  · exact (Matrix.rank_submatrix (jordanMatrix r q F - truncatedJordanMatrix r q F) e.symm
      e.symm).trans rank_jordanMatrix_sub_truncated

end B0099
