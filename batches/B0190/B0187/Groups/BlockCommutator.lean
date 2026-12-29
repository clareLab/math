module

public import B0187.Rank.Field
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace B0187

noncomputable section

open Matrix Statements
open scoped commutatorElement

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

def permutationUnit (k : Type*) [Field k] (e : Equiv.Perm ι) : GL ι k where
  val := (1 : Matrix ι ι k).submatrix e (Equiv.refl ι)
  inv := (1 : Matrix ι ι k).submatrix (Equiv.refl ι) e
  val_inv := by rw [submatrix_mul_equiv, mul_one, submatrix_one_equiv]
  inv_val := by rw [submatrix_mul_equiv, mul_one, submatrix_one_equiv]

theorem permutationUnit_conj (e : Equiv.Perm ι) (M : Matrix ι ι k) :
    (permutationUnit k e : Matrix ι ι k) * M *
      ((permutationUnit k e)⁻¹ : GL ι k) = M.submatrix e e := by
  change (1 : Matrix ι ι k).submatrix e (Equiv.refl ι) * M *
    (1 : Matrix ι ι k).submatrix (Equiv.refl ι) e = _
  rw [one_submatrix_mul, mul_submatrix_one, submatrix_submatrix]
  rfl

variable {n q : ℕ}

def blockUnit (f : Fin q → GL (Fin n) k) : GL (Fin n × Fin q) k where
  val := blockDiagonal fun j => (f j : Matrix (Fin n) (Fin n) k)
  inv := blockDiagonal fun j => ((f j)⁻¹ : GL (Fin n) k).val
  val_inv := by
    rw [← blockDiagonal_mul]
    simp only [Units.mul_inv]
    exact blockDiagonal_one
  inv_val := by
    rw [← blockDiagonal_mul]
    simp only [Units.inv_mul]
    exact blockDiagonal_one

theorem blockUnit_commutator (f : Fin q → GL (Fin n) k) (e : Equiv.Perm (Fin q)) :
    (⁅blockUnit f, permutationUnit k (Equiv.prodCongr (Equiv.refl (Fin n)) e)⁆ :
      GL (Fin n × Fin q) k).val =
        blockDiagonal fun j => (f j * (f (e j))⁻¹).val := by
  have he (A : Fin q → Matrix (Fin n) (Fin n) k) :
      (blockDiagonal A).submatrix (Equiv.prodCongr (Equiv.refl (Fin n)) e)
        (Equiv.prodCongr (Equiv.refl (Fin n)) e) = blockDiagonal (A ∘ e) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp [blockDiagonal_apply, e.injective.eq_iff]
  rw [commutatorElement_def, mul_assoc (blockUnit f), mul_assoc (blockUnit f)]
  simp only [Units.val_mul]
  rw [permutationUnit_conj]
  change blockDiagonal (fun j => (f j).val) *
    (blockDiagonal (fun j => ((f j)⁻¹).val)).submatrix _ _ = _
  rw [he, ← blockDiagonal_mul]
  rfl

theorem rank_blockDiagonal_real (A : Fin q → Matrix (Fin n) (Fin n) k) :
    ((blockDiagonal A).rank : ℝ) = ∑ j, ((A j).rank : ℝ) := by
  simpa only [rankOn_matrixRank] using
    (isSylvesterRank_matrixRank (K := k)).rankOn_blockDiagonal q A

theorem exists_block_commutator (q : ℕ) [NeZero q] :
    ∃ b : GL (Fin n × Fin q) k, ∀ u : GL (Fin n) k, ∃ a : GL (Fin n × Fin q) k,
      ((blockDiagonal (fun _ : Fin q => u.val) - (⁅a, b⁆ : GL (Fin n × Fin q) k).val).rank :
        ℝ) ≤ n := by
  let e := (finRotate q).symm
  refine ⟨permutationUnit k (Equiv.prodCongr (Equiv.refl (Fin n)) e), fun u => ?_⟩
  let f := fun j : Fin q => u ^ j.val
  refine ⟨blockUnit f, ?_⟩
  rw [blockUnit_commutator, ← blockDiagonal_sub, rank_blockDiagonal_real]
  have he (j : Fin q) (hj : j ≠ 0) : f j * (f (e j))⁻¹ = u := by
    rw [mul_inv_eq_iff_eq_mul]
    unfold f e
    rw [coe_finRotate_symm_of_ne_zero hj, ← pow_succ']
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by simpa using hj))]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun j _ hj => by
    rw [Pi.sub_apply, he j hj, sub_self, rank_zero, Nat.cast_zero])]
  exact_mod_cast (rank_le_card_height _).trans (Fintype.card_fin n).le

end

end B0187
