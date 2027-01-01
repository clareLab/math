module

public import B0203.Terms
public import B0177.MatrixTest.Prime
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public noncomputable section

namespace B0203

open B0177 B0179 Matrix

universe u v

section Maps

variable {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S)

theorem directSum_map {m n s t : ℕ} (A : RM R m n) (B : RM R s t) :
    (directSum A B).map f = directSum (A.map f) (B.map f) := by
  simp only [directSum, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_zero _ (map_zero f)]

theorem upperTriangular_map {m n s t : ℕ} (A : RM R m n) (C : RM R m t) (B : RM R s t) :
    (upperTriangular A C B).map f = upperTriangular (A.map f) (C.map f) (B.map f) := by
  simp only [upperTriangular, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_zero _ (map_zero f)]

theorem concatCols_map {m n k : ℕ} (A : RM R m n) (B : RM R m k) :
    (concatCols A B).map f = concatCols (A.map f) (B.map f) := by
  simp only [concatCols, ← Matrix.submatrix_map, Matrix.fromCols_map]

def comapRank (s : SylvesterRank S) : SylvesterRank R where
  rank A := s.rank (A.map f)
  rank_nonneg A := s.rank_nonneg _
  rank_zero m n := by
    simp only [Matrix.map_zero _ (map_zero f)]
    exact s.rank_zero m n
  rank_one := by
    simp only [Matrix.map_one _ (map_zero f) (map_one f)]
    exact s.rank_one
  rank_mul_le_left A B := by
    simp only [Matrix.map_mul]
    exact s.rank_mul_le_left _ _
  rank_mul_le_right A B := by
    simp only [Matrix.map_mul]
    exact s.rank_mul_le_right _ _
  rank_directSum A B := by
    simp only [directSum_map]
    exact s.rank_directSum _ _
  le_rank_upperTriangular A C B := by
    simp only [upperTriangular_map]
    exact s.le_rank_upperTriangular _ _ _

theorem comapRank_rank (s : SylvesterRank S) {m n : ℕ} (A : RM R m n) :
    (comapRank f s).rank A = s.rank (A.map f) := rfl

theorem satisfiesMatrixTest_of_comapRank (s : SylvesterRank S) {n : ℕ}
    (h : (comapRank f s).SatisfiesMatrixTest n) (X J₁ J₂ : RM R n n) :
    s.rank (concatCols (f.mapMatrix J₁ * f.mapMatrix X) (f.mapMatrix J₂ * f.mapMatrix X)) ≤
      s.rank (f.mapMatrix X) + s.rank (f.mapMatrix X ^ 2) +
        2 * s.rank ((f.mapMatrix X + 1) * f.mapMatrix J₁ - f.mapMatrix J₁ * f.mapMatrix X) +
        2 * s.rank ((f.mapMatrix X + 1) * f.mapMatrix J₂ - f.mapMatrix J₂ * f.mapMatrix X) := by
  have key := h X J₁ J₂
  simp only [comapRank_rank, concatCols_map, Matrix.map_mul] at key
  have e₁ : (X ^ 2).map f = f.mapMatrix X ^ 2 := map_pow f.mapMatrix X 2
  have e₂ : ∀ J : RM R n n, ((X + 1) * J - J * X).map f =
      (f.mapMatrix X + 1) * f.mapMatrix J - f.mapMatrix J * f.mapMatrix X := fun J => by
    change f.mapMatrix ((X + 1) * J - J * X) = _
    simp only [map_sub, map_mul, map_add, map_one]
  rw [e₁, e₂, e₂] at key
  exact key

theorem not_isRegular_comapRank (e : R ≃+* S) (s : SylvesterRank S) (hs : ¬ s.IsRegular) :
    ¬ (comapRank e.toRingHom s).IsRegular := by
  intro h
  apply hs
  rw [(matrixInequality.1 S s).1]
  intro n X J₁ J₂
  have key := satisfiesMatrixTest_of_comapRank e.toRingHom s
    ((matrixInequality.1 R _).1.mp h n) (e.symm.toRingHom.mapMatrix X)
    (e.symm.toRingHom.mapMatrix J₁) (e.symm.toRingHom.mapMatrix J₂)
  have hb : ∀ M : RM S n n, e.toRingHom.mapMatrix (e.symm.toRingHom.mapMatrix M) = M :=
    fun M => by
      ext i j
      simp
  simp only [hb] at key
  exact key

end Maps

section Ranks

variable {R : Type u} [Ring R] (r : SylvesterRank R)

theorem rank_add_mul_le_concatCols {m n k : ℕ} (A : RM R m n) (B : RM R m k) (T : RM R k n) :
    r.rank (A + B * T) ≤ r.rank (concatCols A B) := by
  have h : concatCols A B * (Matrix.fromRows (1 : RM R n n) T).submatrix finSumFinEquiv.symm id =
      A + B * T := by
    rw [concatCols, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, Matrix.mul_one,
      Matrix.submatrix_id_id]
  rw [← h]
  exact r.rank_mul_le_left _ _

theorem rankOn_fromRows_zero {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    [DecidableEq ι] (M : Matrix ι κ R) :
    r.rankOn (Matrix.fromRows M (0 : Matrix ι' κ R)) = r.rankOn M := by
  refine le_antisymm ?_ ?_
  · have h := r.rankOn_mul_le_right (Matrix.fromRows (1 : Matrix ι ι R) (0 : Matrix ι' ι R)) M
    rwa [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul] at h
  · have h := r.rankOn_mul_le_right (Matrix.fromCols (1 : Matrix ι ι R) (0 : Matrix ι ι' R))
      (Matrix.fromRows M (0 : Matrix ι' κ R))
    rwa [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] at h

theorem rankOn_fromBlocks_zero_zero {n : ℕ} (A B : RM R n n) :
    r.rankOn (Matrix.fromBlocks A B (0 : RM R n n) 0) = r.rank (concatCols A B) := by
  have h : Matrix.fromBlocks A B (0 : RM R n n) 0 =
      Matrix.fromRows (Matrix.fromCols A B) (0 : Matrix (Fin n) (Fin n ⊕ Fin n) R) := by
    ext (i | i) (j | j) <;> rfl
  rw [h, rankOn_fromRows_zero]
  exact r.rankOn_eq _ (Equiv.refl _) finSumFinEquiv.symm

theorem rankOn_fromBlocks_corner {n : ℕ} (A : RM R n n) :
    r.rankOn (Matrix.fromBlocks A 0 0 (0 : RM R n n)) = r.rank A := by
  rw [r.rankOn_fromBlocks_zero, r.rankOn_zero, add_zero, r.rankOn_fin]

end Ranks

section Padding

variable {R : Type u} [Ring R] {n : ℕ}

def padding (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R ≃+* RM R (n + n) (n + n) :=
  Matrix.reindexRingEquiv R finSumFinEquiv

def blockTuple (X J K : RM R n n) : Fin 4 → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  ![Matrix.fromBlocks X 0 0 0, Matrix.fromBlocks J 0 0 0, Matrix.fromBlocks K 0 0 0,
    Matrix.fromBlocks 0 1 0 0]

def paddedTuple (X J K : RM R n n) : Fin 4 → RM R (n + n) (n + n) :=
  fun i => padding n (blockTuple X J K i)

theorem rank_padding (r : SylvesterRank R) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    r.rank (padding n M) = r.rankOn M := by
  rw [← r.rankOn_fin]
  exact r.rankOn_submatrix_equiv M _ _

theorem eval_paddedTuple (X J K : RM R n n) (t : RingExpr (Fin 4)) :
    RingExpr.eval (paddedTuple X J K) t =
      padding n (RingExpr.eval (blockTuple X J K) t) :=
  eval_map (blockTuple X J K) (padding (R := R) n).toRingHom t

theorem paddedTuple_map {S : Type v} [Ring S] (f : R →+* S) (X J K : RM R n n) (i : Fin 4) :
    f.mapMatrix (paddedTuple X J K i) =
      paddedTuple (f.mapMatrix X) (f.mapMatrix J) (f.mapMatrix K) i := by
  fin_cases i <;>
    simp [paddedTuple, blockTuple, padding, RingHom.mapMatrix_apply, Matrix.reindex_apply,
      ← Matrix.submatrix_map, Matrix.fromBlocks_map]

theorem rank_eval_paddedTuple (r : SylvesterRank R) (X J K : RM R n n) :
    r.rank (RingExpr.eval (paddedTuple X J K) Term.x) +
      r.rank (RingExpr.eval (paddedTuple X J K) Term.square) +
      2 * r.rank (RingExpr.eval (paddedTuple X J K) (Term.twistedCommutator 1)) +
      2 * r.rank (RingExpr.eval (paddedTuple X J K) (Term.twistedCommutator 2)) -
      r.rank (RingExpr.eval (paddedTuple X J K) Term.combination) =
    r.rank X + r.rank (X ^ 2) + 2 * r.rank ((X + 1) * J - J * X) +
      2 * r.rank ((X + 1) * K - K * X) - r.rank (concatCols (J * X) (K * X)) := by
  have h₁ : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = Matrix.fromBlocks 1 0 0 1 :=
    Matrix.fromBlocks_one.symm
  have hx : RingExpr.eval (blockTuple X J K) Term.x = Matrix.fromBlocks X 0 0 0 := rfl
  have hsq : RingExpr.eval (blockTuple X J K) Term.square = Matrix.fromBlocks (X * X) 0 0 0 := by
    simp [eval_square, blockTuple, Matrix.fromBlocks_multiply]
  have hD : ∀ (j : Fin 4) (M : RM R n n), blockTuple X J K j = Matrix.fromBlocks M 0 0 0 →
      RingExpr.eval (blockTuple X J K) (Term.twistedCommutator j) =
        Matrix.fromBlocks ((X + 1) * M - M * X) 0 0 0 := by
    intro j M hj
    rw [eval_twistedCommutator, hj, h₁]
    simp [blockTuple, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply, sub_eq_add_neg,
      Matrix.fromBlocks_neg, -Matrix.fromBlocks_one]
  have hZ : RingExpr.eval (blockTuple X J K) Term.combination =
      Matrix.fromBlocks (J * X) (K * X) 0 0 := by
    simp [eval_combination, blockTuple, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp only [eval_paddedTuple, rank_padding]
  rw [hx, hsq, hD 1 J rfl, hD 2 K rfl, hZ, rankOn_fromBlocks_corner, rankOn_fromBlocks_corner,
    rankOn_fromBlocks_corner, rankOn_fromBlocks_corner, rankOn_fromBlocks_zero_zero, pow_two]

end Padding

end B0203
