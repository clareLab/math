module

public import B0183.ProP.ResidueComparison

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.MatrixRepresentation

open Matrix Series

universe u v w z

variable {K : Type u} [Field K] {ι : Type v} {κ : Type w} {γ : Type z}
  [Fintype ι] [Fintype κ] [Fintype γ] [DecidableEq ι] [DecidableEq κ]

theorem rank_fromBlocks {s : K} (hs : s ≠ 0) (D : Matrix ι γ K)
    (P : Matrix ι κ K) (Q : Matrix κ γ K) :
    (fromBlocks D P (-Q) (s • (1 : Matrix κ κ K))).rank ≤
      (s • D + P * Q).rank + Fintype.card κ := by
  let L := fromBlocks (s • (1 : Matrix ι ι K)) (-P) 0 (1 : Matrix κ κ K)
  have hL : IsUnit L.det := by
    unfold L
    rw [det_fromBlocks_zero₂₁, det_smul, det_one, det_one, mul_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hs)
  rw [← rank_mul_eq_right_of_isUnit_det L _ hL]
  obtain ⟨A, B, hAB⟩ := exists_eq_mul_of_rank (s • D + P * Q)
  let M := fromBlocks A 0 0 (1 : Matrix κ κ K)
  let N := fromBlocks B 0 (-Q) (s • (1 : Matrix κ κ K))
  have he : L * fromBlocks D P (-Q) (s • (1 : Matrix κ κ K)) = M * N := by
    unfold L M N
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp [← hAB, Matrix.smul_mul, Matrix.mul_smul]
  rw [he]
  refine (rank_mul_le_left M N).trans (M.rank_le_card_width.trans ?_)
  rw [Fintype.card_sum, Fintype.card_fin]

variable {S : Type u} [Ring S] {R : Type w} [CommRing R] {a c r : ℕ}

def evaluate (φ : S →+* Matrix ι ι R) (A : Mat S a c) :
    Matrix (Fin a × ι) (Fin c × ι) R :=
  Matrix.of fun i j => φ (A i.1 j.1) i.2 j.2

def border (s : S) (D : Mat S a c) (P : Mat S a r) (Q : Mat S r c) :
    Mat S (a + r) (c + r) :=
  (fromBlocks D P (-Q) (diagonal fun _ => s)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

variable (φ : S →+* Matrix ι ι R) {s : S} {t : R} (ht : φ s = t • 1)
    (D : Mat S a c) (P : Mat S a r) (Q : Mat S r c) {F : Mat S a c}

include ht in
theorem evaluate_border :
    (evaluate φ (border s D P Q)).submatrix (borderEquiv a r ι) (borderEquiv c r ι) =
      fromBlocks (evaluate φ D) (evaluate φ P) (-evaluate φ Q)
        (t • (1 : Matrix (Fin r × ι) (Fin r × ι) R)) := by
  refine Matrix.ext fun i j => ?_
  rcases i with ⟨i, x⟩ | ⟨i, x⟩ <;> rcases j with ⟨j, y⟩ | ⟨j, y⟩ <;>
    simp [evaluate, borderEquiv, border, diagonal_apply, ht, Matrix.one_apply,
      apply_ite φ, Prod.mk.injEq]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply, mul_ite]

include ht in
theorem evaluate_eq (h : ∀ i j, F i j = s * D i j + (P * Q) i j) :
    evaluate φ F = t • evaluate φ D + evaluate φ P * evaluate φ Q := by
  refine Matrix.ext fun i j => ?_
  simp only [evaluate, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, h, map_add,
    map_mul, ht, Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply, Fintype.sum_prod_type,
    Matrix.of_apply]

include ht in
theorem det_border [IsDomain R] (hne : t ≠ 0)
    (h : ∀ i j, F i j = s * D i j + (P * Q) i j)
    {α : Type*} [Fintype α] [DecidableEq α] (i : α → Fin a × ι) (j : α → Fin c × ι)
    (hα : r * Fintype.card ι < Fintype.card α) :
    t * ((evaluate φ (border s D P Q)).submatrix
      (borderEquiv a r ι ∘ Sum.map i id) (borderEquiv c r ι ∘ Sum.map j id)).det ∣
        ((evaluate φ F).submatrix i j).det := by
  rw [← Matrix.submatrix_submatrix, evaluate_border φ ht, evaluate_eq φ ht D P Q h]
  have he : (fromBlocks (evaluate φ D) (evaluate φ P) (-evaluate φ Q)
      (t • (1 : Matrix (Fin r × ι) (Fin r × ι) R))).submatrix (Sum.map i id) (Sum.map j id) =
      fromBlocks ((evaluate φ D).submatrix i j) ((evaluate φ P).submatrix i id)
        (-((evaluate φ Q).submatrix id j)) (t • 1) := by
    refine Matrix.ext fun x y => ?_
    cases x <;> cases y <;> rfl
  rw [he]
  exact det_borderedMatrix_dvd hne ((evaluate φ D).submatrix i j)
    ((evaluate φ P).submatrix i id) ((evaluate φ Q).submatrix id j)
    (by simpa using hα)

theorem rank_border {L : Type w} [Field L] (ψ : S →+* Matrix ι ι L)
    {u : L} (he : ψ s = u • 1) (hu : u ≠ 0)
    (h : ∀ i j, F i j = s * D i j + (P * Q) i j) :
    (evaluate ψ (border s D P Q)).rank ≤ (evaluate ψ F).rank + r * Fintype.card ι := by
  rw [← Matrix.rank_submatrix _ (borderEquiv a r ι) (borderEquiv c r ι),
    evaluate_border ψ he, evaluate_eq ψ he D P Q h]
  simpa using rank_fromBlocks hu (evaluate ψ D) (evaluate ψ P) (evaluate ψ Q)

end B0183.MatrixRepresentation
