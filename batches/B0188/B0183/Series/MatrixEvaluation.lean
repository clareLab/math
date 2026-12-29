module

public import B0183.LinearAlgebra.BorderedMatrix
public import B0183.Statements.Auxiliary
public import B0176.Series.Generation

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

open Matrix

universe u v w z

variable {R : Type u} [CommRing R] {X : Type v} {K : Type w} [CommRing K]
  {ι : Type z} [Fintype ι] [DecidableEq ι] {a b n r : ℕ}

def matrixEvaluation (φ : Series R X →+* Matrix ι ι K) (A : Mat (Series R X) a b) :
    Matrix (Fin a × ι) (Fin b × ι) K :=
  Matrix.of fun i j => φ (A i.1 j.1) i.2 j.2

theorem matrixEvaluation_mul (φ : Series R X →+* Matrix ι ι K)
    (A : Mat (Series R X) a r) (B : Mat (Series R X) r b) :
    matrixEvaluation φ (A * B) = matrixEvaluation φ A * matrixEvaluation φ B := by
  refine Matrix.ext fun i j => ?_
  simp only [matrixEvaluation, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul,
    Matrix.sum_apply, Fintype.sum_prod_type]

def borderedMatrix (s : R) (D : Mat (Series R X) n n) (P : Mat (Series R X) n r)
    (Q : Mat (Series R X) r n) : Mat (Series R X) (n + r) (n + r) :=
  (fromBlocks D P (-Q) (diagonal fun _ => C s)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

def borderEquiv (n r : ℕ) (ι : Type z) :
    (Fin n × ι) ⊕ (Fin r × ι) ≃ Fin (n + r) × ι :=
  (Equiv.sumProdDistrib (Fin n) (Fin r) ι).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl ι))

variable (φ : Series R X →+* Matrix ι ι K) {s : R} {t : K} (hs : φ (C s) = t • 1)
    (D : Mat (Series R X) n n) (P : Mat (Series R X) n r) (Q : Mat (Series R X) r n)

include hs in
theorem matrixEvaluation_borderedMatrix :
    (matrixEvaluation φ (borderedMatrix s D P Q)).submatrix
      (borderEquiv n r ι) (borderEquiv n r ι) =
        fromBlocks (matrixEvaluation φ D) (matrixEvaluation φ P)
          (-matrixEvaluation φ Q) (t • (1 : Matrix (Fin r × ι) (Fin r × ι) K)) := by
  refine Matrix.ext fun i j => ?_
  rcases i with ⟨i, x⟩ | ⟨i, x⟩ <;> rcases j with ⟨j, y⟩ | ⟨j, y⟩ <;>
    simp [matrixEvaluation, borderEquiv, borderedMatrix, Matrix.diagonal_apply, hs,
      Matrix.one_apply, apply_ite φ, Prod.mk.injEq]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply, mul_ite]

include hs in
theorem matrixEvaluation_add_mul {F : Mat (Series R X) n n}
    (hF : ∀ i j, F i j = C s * D i j + (P * Q) i j) :
    matrixEvaluation φ F = t • matrixEvaluation φ D +
      matrixEvaluation φ P * matrixEvaluation φ Q := by
  rw [← matrixEvaluation_mul]
  refine Matrix.ext fun i j => ?_
  simp only [matrixEvaluation, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, hF,
    map_add, map_mul, hs, Matrix.smul_mul, Matrix.one_mul]

omit [CommRing K] in
theorem submatrix_fromBlocks {α β γ : Type*} (A : Matrix α α K)
    (B : Matrix α β K) (C : Matrix β α K) (D : Matrix β β K) (i j : γ → α) :
    (fromBlocks A B C D).submatrix (Sum.map i id) (Sum.map j id) =
      fromBlocks (A.submatrix i j) (B.submatrix i id) (C.submatrix id j) D := by
  refine Matrix.ext fun x y => ?_
  cases x <;> cases y <;> rfl

include hs in
theorem det_borderedMatrix_submatrix [IsDomain K] (ht : t ≠ 0) {F : Mat (Series R X) n n}
    (hF : ∀ i j, F i j = C s * D i j + (P * Q) i j)
    {α : Type*} [Fintype α] [DecidableEq α] (i j : α → Fin n × ι)
    (h : r * Fintype.card ι < Fintype.card α) :
    let k := borderEquiv n r ι
    t * ((matrixEvaluation φ (borderedMatrix s D P Q)).submatrix
      (k ∘ Sum.map i id) (k ∘ Sum.map j id)).det ∣
        ((matrixEvaluation φ F).submatrix i j).det := by
  dsimp only
  rw [← Matrix.submatrix_submatrix, matrixEvaluation_borderedMatrix φ hs,
    submatrix_fromBlocks, matrixEvaluation_add_mul φ hs D P Q hF]
  exact det_borderedMatrix_dvd ht ((matrixEvaluation φ D).submatrix i j)
    ((matrixEvaluation φ P).submatrix i id) ((matrixEvaluation φ Q).submatrix id j)
    (by simpa using h)

theorem rank_borderedMatrix {L : Type w} [Field L] (ψ : Series R X →+* Matrix ι ι L)
    {u : L} (he : ψ (C s) = u • 1) (hu : u ≠ 0) {F : Mat (Series R X) n n}
    (hF : ∀ i j, F i j = C s * D i j + (P * Q) i j) :
    (matrixEvaluation ψ (borderedMatrix s D P Q)).rank ≤
      (matrixEvaluation ψ F).rank + r * Fintype.card ι := by
  rw [← Matrix.rank_submatrix _ (borderEquiv n r ι) (borderEquiv n r ι),
    matrixEvaluation_borderedMatrix ψ he, matrixEvaluation_add_mul ψ he D P Q hF]
  simpa using rank_borderedMatrix_le hu (matrixEvaluation ψ D)
    (matrixEvaluation ψ P) (matrixEvaluation ψ Q)

end B0183.Series
