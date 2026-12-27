module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import B0169.GenericRank

@[expose] public section

namespace B0169

open Matrix Polynomial

variable {F : Type*} [Field F]

local notation "u" => (RatFunc.X : RatFunc F)

theorem det_smul_one_add_map_ne_zero {s : Type*} [Fintype s] [DecidableEq s] (W : Matrix s s F) :
    (u • (1 : Matrix s s (RatFunc F)) + W.map (algebraMap F (RatFunc F))).det ≠ 0 := by
  have e : u • (1 : Matrix s s (RatFunc F)) + W.map (algebraMap F (RatFunc F)) =
      (algebraMap F[X] (RatFunc F)).mapMatrix (charmatrix (-W)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    · simp [hij, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  rw [e, ← RingHom.map_det]
  intro h
  exact (charpoly_monic (-W)).ne_zero
    (IsFractionRing.injective F[X] (RatFunc F) (h.trans (map_zero _).symm))

theorem add_rank_le_rank_smul_add {m n d₁ d₂ : Type*} [Fintype m] [Fintype n] [Fintype d₁]
    [Fintype d₂] [DecidableEq m] [DecidableEq n] (L M : Matrix m n F) (P₁ : Matrix m d₁ F)
    (P₂ : Matrix n d₂ F) (h₁ : P₁ᵀ * L = 0) (h₂ : L * P₂ = 0) :
    L.rank + (P₁ᵀ * M * P₂).rank ≤
      (u • L.map (algebraMap F (RatFunc F)) + M.map (algebraMap F (RatFunc F))).rank := by
  classical
  set φ := algebraMap F (RatFunc F)
  set N := P₁ᵀ * M * P₂
  obtain ⟨rL, cL, hL⟩ := exists_submatrix_det_ne_zero L
  obtain ⟨rN, cN, hN⟩ := exists_submatrix_det_ne_zero N
  let Sr : Matrix m (Fin L.rank) F := Matrix.of fun a j => if a = rL j then 1 else 0
  let Sc : Matrix n (Fin L.rank) F := Matrix.of fun b j => if b = cL j then 1 else 0
  set Q₁ : Matrix m (Fin N.rank ⊕ Fin L.rank) F := fromCols (P₁.submatrix id rN) Sr
  set Q₂ : Matrix n (Fin N.rank ⊕ Fin L.rank) F := fromCols (P₂.submatrix id cN) Sc
  set Ls := L.submatrix rL cL
  set Ns := N.submatrix rN cN
  set Ms := M.submatrix rL cL
  set A := (P₁.submatrix id rN)ᵀ * M * Sc
  set B := M.submatrix rL id * P₂.submatrix id cN
  have hSrL : ∀ Y : Matrix m n F, Srᵀ * Y = Y.submatrix rL id := by
    intro Y
    ext i b
    simp [Sr, Matrix.mul_apply]
  have hSc : ∀ Y : Matrix (Fin L.rank) n F, Y * Sc = Y.submatrix id cL := by
    intro Y
    ext i j
    simp [Sc, Matrix.mul_apply]
  have hA0 : (P₁.submatrix id rN)ᵀ * L = 0 := by
    have e : (P₁.submatrix id rN)ᵀ * L = (P₁ᵀ * L).submatrix rN id := by
      ext i b
      simp [Matrix.mul_apply]
    rw [e, h₁]
    rfl
  have hB0 : L.submatrix rL id * P₂.submatrix id cN = 0 := by
    have e : L.submatrix rL id * P₂.submatrix id cN = (L * P₂).submatrix rL cN := by
      ext i j
      simp [Matrix.mul_apply]
    rw [e, h₂]
    rfl
  have hNs : (P₁.submatrix id rN)ᵀ * M * P₂.submatrix id cN = Ns := by
    ext i j
    simp [Ns, N, Matrix.mul_apply]
  have hKL : Q₁ᵀ * L * Q₂ = fromBlocks 0 0 0 Ls := by
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, hA0, hSrL, hB0, hSc,
      Matrix.zero_mul, Matrix.zero_mul]
    rfl
  have hKM : Q₁ᵀ * M * Q₂ = fromBlocks Ns A B Ms := by
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, hNs, hSc, hSrL]
    rfl
  set Xu := u • L.map φ + M.map φ
  have hZ : (Q₁.map φ)ᵀ * Xu * Q₂.map φ =
      fromBlocks (Ns.map φ) (A.map φ) (B.map φ) (u • Ls.map φ + Ms.map φ) := by
    have e : (Q₁.map φ)ᵀ * Xu * Q₂.map φ =
        u • (Q₁ᵀ * L * Q₂).map φ + (Q₁ᵀ * M * Q₂).map φ := by
      simp only [Xu, Matrix.map_mul, Matrix.transpose_map, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [e, hKL, hKM]
    ext (i | i) (j | j) <;> simp
  have hNs0 : Ns.det ≠ 0 := hN
  have hLs0 : Ls.det ≠ 0 := hL
  let : Invertible Ns := Matrix.invertibleOfIsUnitDet Ns (isUnit_iff_ne_zero.2 hNs0)
  let : Invertible Ls := Matrix.invertibleOfIsUnitDet Ls (isUnit_iff_ne_zero.2 hLs0)
  have hmap : ∀ U : Matrix (Fin N.rank) (Fin N.rank) F, (U.map φ).det = φ U.det := by
    intro U
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hmap' : ∀ U : Matrix (Fin L.rank) (Fin L.rank) F, (U.map φ).det = φ U.det := by
    intro U
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  let : Invertible (Ns.map φ) := Matrix.invertibleOfIsUnitDet _
    (isUnit_iff_ne_zero.2 (by rw [hmap]; exact (map_ne_zero φ).2 hNs0))
  have hinv : ⅟(Ns.map φ) = (⅟Ns).map φ := invOf_eq_right_inv (by
    rw [← Matrix.map_mul, mul_invOf_self, Matrix.map_one _ (map_zero φ) (map_one φ)])
  set W := ⅟Ls * (Ms - B * ⅟Ns * A) with hW
  have hschur : u • Ls.map φ + Ms.map φ - B.map φ * ⅟(Ns.map φ) * A.map φ =
      Ls.map φ * (u • (1 : Matrix (Fin L.rank) (Fin L.rank) (RatFunc F)) + W.map φ) := by
    rw [hinv, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_mul, hW, mul_invOf_cancel_left, add_sub_assoc]
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, map_sub]
  have hdet : ((Q₁.map φ)ᵀ * Xu * Q₂.map φ).det ≠ 0 := by
    rw [hZ, det_fromBlocks₁₁, hschur, Matrix.det_mul]
    refine mul_ne_zero (by rw [hmap]; exact (map_ne_zero φ).2 hNs0) (mul_ne_zero ?_ ?_)
    · rw [hmap']
      exact (map_ne_zero φ).2 hLs0
    · exact det_smul_one_add_map_ne_zero W
  have hrank := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hrank
  have hle : ((Q₁.map φ)ᵀ * Xu * Q₂.map φ).rank ≤ Xu.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  omega

end B0169
