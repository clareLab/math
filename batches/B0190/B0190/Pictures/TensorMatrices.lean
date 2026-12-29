module

public import B0190.Pictures.MatrixTests
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace B0190

open B0187

noncomputable section

open Matrix
open scoped Kronecker

variable {J V W k : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Field k] {D : ℕ}

def tensorMatrix (A : J → Matrix V V k) : Matrix (J → V) (J → V) k :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

omit [DecidableEq V] in
theorem tensorMatrix_mul_entry (A B : J → Matrix V V k) (x y : J → V) :
    tensorMatrix (fun i => A i * B i) x y = (tensorMatrix A * tensorMatrix B) x y := by
  rw [tensorMatrix, Matrix.of_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i v => A i (x i) v * B i v (y i))

omit [Fintype V] [DecidableEq J] in
theorem tensorMatrix_one :
    tensorMatrix (fun _ : J => (1 : Matrix V V k)) = 1 := by
  ext x y
  rw [tensorMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

def tensorRepresentation : (J → GL V k) →* GL (J → V) k :=
  MonoidHom.toHomUnits {
    toFun A := tensorMatrix fun j => (A j).val
    map_one' := tensorMatrix_one
    map_mul' := fun A B => Matrix.ext (tensorMatrix_mul_entry (fun j => (A j).val)
      (fun j => (B j).val)) }

theorem tensorRepresentation_apply (A : J → GL V k) (x y : J → V) :
    (tensorRepresentation A).val x y = ∏ j, (A j).val (x j) (y j) := rfl

theorem tensorRepresentation_column (A : J → GL V k) (x y : J → V)
    (h : ∀ j v, (A j).val v (x j) = if v = y j then 1 else 0) (z : J → V) :
    (tensorRepresentation A).val z x = if z = y then 1 else 0 := by
  rw [tensorRepresentation_apply]
  by_cases he : z = y
  · subst z
    simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h, hi])

def amplification (e : Fin D ≃ V × W) : GL V k →* GL (Fin D) k :=
  MonoidHom.toHomUnits {
    toFun A := reindexAlgEquiv k k e.symm (A.val ⊗ₖ (1 : Matrix W W k))
    map_one' := by rw [Units.val_one, one_kronecker_one, map_one]
    map_mul' := by
      intro A B
      simp only [Units.val_mul, ← map_mul, ← mul_kronecker_mul, one_mul] }

theorem amplification_apply (e : Fin D ≃ V × W) (A : GL V k) (x y : Fin D) :
    (amplification e A).val x y =
      if (e x).2 = (e y).2 then A.val (e x).1 (e y).1 else 0 := by
  change reindexAlgEquiv k k e.symm (A.val ⊗ₖ (1 : Matrix W W k)) x y = _
  simp [coe_reindexAlgEquiv, reindex_apply, kroneckerMap_apply, Matrix.one_apply]

theorem rank_amplification_sub (e : Fin D ≃ V × W) (A B : GL V k) :
    ((amplification e A).val - (amplification e B).val).rank =
      (A.val - B.val).rank * Fintype.card W := by
  change (reindexAlgEquiv k k e.symm (A.val ⊗ₖ (1 : Matrix W W k)) -
    reindexAlgEquiv k k e.symm (B.val ⊗ₖ (1 : Matrix W W k))).rank = _
  have he : A.val ⊗ₖ (1 : Matrix W W k) - B.val ⊗ₖ (1 : Matrix W W k) =
      (A.val - B.val) ⊗ₖ (1 : Matrix W W k) := by
    ext
    simp [kroneckerMap_apply, sub_mul]
  rw [← map_sub, coe_reindexAlgEquiv, rank_reindex, he, rank_kronecker, rank_one]

theorem amplification_column (e : Fin D ≃ V × W) (A : GL V k) (x y : Fin D)
    (hw : (e y).2 = (e x).2)
    (h : ∀ v, A.val v (e x).1 = if v = (e y).1 then 1 else 0) (z : Fin D) :
    (amplification e A).val z x = if z = y then 1 else 0 := by
  rw [amplification_apply, h, ← hw]
  by_cases he : z = y
  · subst z
    simp
  rw [ite_eq_right he]
  split
  · rename_i h₂
    exact ite_eq_right fun h₁ => he (e.injective (Prod.ext h₁ h₂))
  · rfl

end

end B0190
