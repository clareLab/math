module

public import B0138.Matrix.RankDrop
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

namespace B0138

open Matrix Polynomial Finset

variable {K : Type*} [Field K]

theorem rank_map_le_rank_map {R L : Type*} [CommRing R] [Field L] {m n : Type*} [Fintype m]
    [Fintype n] (f : R →+* K) {g : R →+* L} (hg : Function.Injective g) (A : Matrix m n R) :
    (A.map f).rank ≤ (A.map g).rank := by
  classical
  obtain ⟨e, e', h⟩ := exists_submatrix_det_ne_zero (A.map f)
  have h2 : ((A.map g).submatrix e e').det ≠ 0 := by
    rw [submatrix_map, det_map]
    intro h0
    apply h
    rw [submatrix_map, det_map]
    have h3 : (A.submatrix e e').det = 0 := hg (by rw [h0, map_zero])
    rw [h3, map_zero]
  calc (A.map f).rank = Fintype.card (Fin (A.map f).rank) := (Fintype.card_fin _).symm
    _ = ((A.map g).submatrix e e').rank := (rank_of_det_ne_zero h2).symm
    _ ≤ (A.map g).rank := rank_submatrix_le _ _ _

theorem rank_add_rank_le_rank_fromBlocks {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] (A : Matrix m n K) (D : Matrix m' n' K) :
    A.rank + D.rank ≤ (fromBlocks A 0 0 D).rank := by
  classical
  obtain ⟨e, f, hA⟩ := exists_submatrix_det_ne_zero A
  obtain ⟨e', f', hD⟩ := exists_submatrix_det_ne_zero D
  have hsub : (fromBlocks A 0 0 D).submatrix (Sum.map e e') (Sum.map f f') =
      fromBlocks (A.submatrix e f) 0 0 (D.submatrix e' f') := by
    ext (i | i) (j | j) <;> rfl
  have hdet : ((fromBlocks A 0 0 D).submatrix (Sum.map e e') (Sum.map f f')).det ≠ 0 := by
    rw [hsub, det_fromBlocks_zero₂₁]
    exact mul_ne_zero hA hD
  calc A.rank + D.rank = Fintype.card (Fin A.rank ⊕ Fin D.rank) := by simp
    _ = _ := (rank_of_det_ne_zero hdet).symm
    _ ≤ _ := rank_submatrix_le _ _ _

theorem card_add_rank_le_rank_fromBlocks {ι m' n' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n'] {A : Matrix ι ι K}
    (hA : A.det ≠ 0) (B : Matrix ι n' K) (C : Matrix m' ι K) (D : Matrix m' n' K) :
    Fintype.card ι + (D - C * A⁻¹ * B).rank ≤ (fromBlocks A B C D).rank := by
  let _ : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hA)
  rw [fromBlocks_eq_of_invertible₁₁, invOf_eq_nonsing_inv,
    rank_mul_eq_left_of_isUnit_det _ _ (by simp),
    rank_mul_eq_right_of_isUnit_det _ _ (by simp)]
  refine le_of_eq_of_le ?_ (rank_add_rank_le_rank_fromBlocks A (D - C * A⁻¹ * B))
  rw [rank_of_det_ne_zero hA]

theorem card_add_rank_le_rank_fromBlocks_polynomial {ι m' n' : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    {A : Matrix ι ι K[X]} (hA : A.det ≠ 0) (B : Matrix ι n' K[X]) (C : Matrix m' ι K[X])
    (D : Matrix m' n' K[X]) :
    Fintype.card ι + ((A.det • D - C * A.adjugate * B).map (algebraMap K[X] (RatFunc K))).rank ≤
      ((fromBlocks A B C D).map (algebraMap K[X] (RatFunc K))).rank := by
  set g := algebraMap K[X] (RatFunc K)
  have hg : Function.Injective g := IsFractionRing.injective K[X] (RatFunc K)
  have hA' : (A.map g).det ≠ 0 := by
    rw [det_map]
    exact (map_ne_zero_iff g hg).2 hA
  have hadj : A.adjugate.map g = (A.map g).adjugate := RingHom.map_adjugate g A
  have hinv : (A.map g)⁻¹ = (A.map g).det⁻¹ • (A.map g).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have hs : (A.det • D).map g = (A.map g).det • D.map g := by
    ext i j
    simp [det_map]
  have he : (A.det • D - C * A.adjugate * B).map g =
      (A.map g).det • (D.map g - C.map g * (A.map g)⁻¹ * B.map g) := by
    rw [Matrix.map_sub _ (map_sub g), hs, Matrix.map_mul, Matrix.map_mul, hadj, hinv,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul, mul_inv_cancel₀ hA', one_smul]
  rw [fromBlocks_map, he, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hA')]
  exact card_add_rank_le_rank_fromBlocks hA' _ _ _

end B0138
