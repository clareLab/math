module

public import B0112.Linear.Padding
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0112

open Matrix

variable {F : Type*} [Field F]

def sumEquiv {p q n : ℕ} (h : p + q = n) : Fin p ⊕ Fin q ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

theorem sumEquiv_inl {p q n : ℕ} (h : p + q = n) (i : Fin p) :
    ((sumEquiv h (Sum.inl i) : Fin n) : ℕ) = i := by
  simp [sumEquiv]

theorem sumEquiv_inr {p q n : ℕ} (h : p + q = n) (i : Fin q) :
    ((sumEquiv h (Sum.inr i) : Fin n) : ℕ) = p + i := by
  simp [sumEquiv]

variable (F) in
def blockDiagonalHom (p q : ℕ) :
    Matrix (Fin p) (Fin p) F × Matrix (Fin q) (Fin q) F →ₐ[F]
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) F where
  toFun X := Matrix.fromBlocks X.1 0 0 X.2
  map_one' := Matrix.fromBlocks_one
  map_mul' X Y := by simp [Matrix.fromBlocks_multiply]
  map_zero' := Matrix.fromBlocks_zero
  map_add' X Y := by simp [Matrix.fromBlocks_add]
  commutes' r := by
    change Matrix.fromBlocks (algebraMap F _ r) 0 0 (algebraMap F _ r) = algebraMap F _ r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp only [smul_zero]

noncomputable def blockSum {p q n : ℕ} (h : p + q = n) :
    Matrix (Fin p) (Fin p) F × Matrix (Fin q) (Fin q) F →ₐ[F] Matrix (Fin n) (Fin n) F :=
  (Matrix.reindexAlgEquiv F F (sumEquiv h)).toAlgHom.comp (blockDiagonalHom F p q)

theorem blockSum_apply {p q n : ℕ} (h : p + q = n) (X : Matrix (Fin p) (Fin p) F)
    (Y : Matrix (Fin q) (Fin q) F) (i j : Fin n) :
    blockSum h (X, Y) i j =
      Matrix.fromBlocks X 0 0 Y ((sumEquiv h).symm i) ((sumEquiv h).symm j) := by
  simp [blockSum, blockDiagonalHom]

theorem lift_blockSum {d p q n : ℕ} (h : p + q = n) (C : Fin d → Matrix (Fin p) (Fin p) F)
    (E : Fin d → Matrix (Fin q) (Fin q) F) (x : FreeAlgebra F (Fin d)) :
    FreeAlgebra.lift F (fun k => blockSum h (C k, E k)) x =
      blockSum h (FreeAlgebra.lift F C x, FreeAlgebra.lift F E x) := by
  have e : FreeAlgebra.lift F (fun k => blockSum h (C k, E k)) =
      (blockSum h).comp ((FreeAlgebra.lift F C).prod (FreeAlgebra.lift F E)) :=
    FreeAlgebra.hom_ext (funext fun k => by simp)
  rw [e]
  rfl

theorem blockSum_mul_inclusion {p q n : ℕ} (h : p + q = n) (X : Matrix (Fin p) (Fin p) F)
    (Y : Matrix (Fin q) (Fin q) F) :
    blockSum h (X, Y) * inclusion p n = inclusion p n * X := by
  ext i k
  rw [mul_inclusion_apply (by omega), inclusion_mul_apply, blockSum_apply]
  have hk : (sumEquiv h).symm ⟨k, lt_of_lt_of_le k.2 (by omega)⟩ = Sum.inl k := by
    rw [Equiv.symm_apply_eq]
    ext
    rw [sumEquiv_inl]
  rw [hk]
  rcases hi : (sumEquiv h).symm i with i' | i'
  · have hi' : (i : ℕ) = i' := by
      rw [← sumEquiv_inl h i', ← hi, Equiv.apply_symm_apply]
    have hlt : (i : ℕ) < p := hi' ▸ i'.2
    simp only [hlt, ↓reduceDIte]
    simp only [Matrix.fromBlocks_apply₁₁]
    congr 1
    exact Fin.ext hi'.symm
  · have hi' : (i : ℕ) = p + i' := by
      rw [← sumEquiv_inr h i', ← hi, Equiv.apply_symm_apply]
    have hlt : ¬ (i : ℕ) < p := by omega
    simp only [hlt, ↓reduceDIte]
    simp

theorem rank_blockSum_sub_padding_le {p q n : ℕ} (h : p + q = n) (X : Matrix (Fin p) (Fin p) F)
    (Y : Matrix (Fin q) (Fin q) F) :
    (blockSum h (X, Y) - inclusion p n * X * projection p n).rank ≤ q := by
  set M := blockSum h (X, Y) - inclusion p n * X * projection p n with hM
  have hMJ : M * (inclusion p n : Matrix (Fin n) (Fin p) F) = 0 := by
    rw [hM, Matrix.sub_mul, blockSum_mul_inclusion, Matrix.mul_assoc (inclusion p n * X),
      projection_mul_inclusion (by omega), Matrix.mul_one, sub_self]
  have e : M = M * (1 - (inclusion p n : Matrix (Fin n) (Fin p) F) * projection p n) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hMJ, Matrix.zero_mul, sub_zero]
  rw [e]
  exact (rank_mul_one_sub_le (by omega) M).trans (by omega)

theorem lift_blockSum_eq_zero {d r p q n : ℕ} (h : p + q = n) (P : Fin r → FreeAlgebra F (Fin d))
    (C : Fin d → Matrix (Fin p) (Fin p) F) (E : Fin d → Matrix (Fin q) (Fin q) F)
    (hC : ∀ i, FreeAlgebra.lift F C (P i) = 0) (hE : ∀ i, FreeAlgebra.lift F E (P i) = 0)
    (i : Fin r) : FreeAlgebra.lift F (fun k => blockSum h (C k, E k)) (P i) = 0 := by
  rw [lift_blockSum, hC, hE, Prod.mk_zero_zero, map_zero]

end B0112
