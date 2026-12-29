module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0189.Pencil

open Matrix Module

variable {K : Type*} [Field K] {l m n o m' n' : Type*} [Fintype l] [Fintype m] [Fintype n]
  [Fintype o] [Fintype m'] [Fintype n']

omit [Fintype m] in
theorem rank_add_le' (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro x ⟨v, rfl⟩
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ v) (LinearMap.mem_range_self _ v)

omit [Fintype m'] in
theorem rank_fromBlocks_left (A : Matrix m n K) :
    (Matrix.fromBlocks A 0 0 (0 : Matrix m' n' K)).rank ≤ A.rank := by
  classical
  have h : Matrix.fromBlocks A 0 0 (0 : Matrix m' n' K) =
      (Matrix.of fun (i : m ⊕ m') (k : m) => if i = Sum.inl k then (1 : K) else 0) * A *
        (Matrix.of fun (k : n) (j : n ⊕ n') => if j = Sum.inl k then (1 : K) else 0) := by
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply]
  rw [h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

omit [Fintype m] in
theorem rank_fromBlocks_right (B : Matrix m' n' K) :
    (Matrix.fromBlocks (0 : Matrix m n K) 0 0 B).rank ≤ B.rank := by
  classical
  have h : Matrix.fromBlocks (0 : Matrix m n K) 0 0 B =
      (Matrix.of fun (i : m ⊕ m') (k : m') => if i = Sum.inr k then (1 : K) else 0) * B *
        (Matrix.of fun (k : n') (j : n ⊕ n') => if j = Sum.inr k then (1 : K) else 0) := by
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply]
  rw [h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_fromBlocks_zero_le (A : Matrix m n K) (B : Matrix m' n' K) :
    (Matrix.fromBlocks A 0 0 B).rank ≤ A.rank + B.rank := by
  classical
  have h : Matrix.fromBlocks A 0 0 B = Matrix.fromBlocks A 0 0 0 + Matrix.fromBlocks 0 0 0 B := by
    rw [Matrix.fromBlocks_add]
    simp
  rw [h]
  exact (rank_add_le' _ _).trans (add_le_add (rank_fromBlocks_left A) (rank_fromBlocks_right B))

theorem exists_mul_mul_self [DecidableEq m] [DecidableEq n] (D : Matrix m n K) :
    ∃ E : Matrix n m K, D * E * D = D := by
  set S : Matrix (m ⊕ n) (m ⊕ n) K := Matrix.fromBlocks 0 D 0 0
  obtain ⟨V, U, e, hV, hU, hVSU⟩ := Matrix.exists_rank_normal_form S
  have hJ : (V * S * U) * (V * S * U) = V * S * U := by
    rw [hVSU, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp
  have key : S * (U * V) * S = S := by
    have h₁ : V * (S * (U * V) * S) * U = V * S * U := by
      calc V * (S * (U * V) * S) * U = (V * S * U) * (V * S * U) := by
            simp only [Matrix.mul_assoc]
        _ = V * S * U := hJ
    have h₂ : V * (S * (U * V) * S) = V * S := hU.mul_left_injective h₁
    exact hV.mul_right_injective h₂
  refine ⟨(U * V).toBlocks₂₁, ?_⟩
  have h₃ := congrArg Matrix.toBlocks₁₂ key
  rw [← Matrix.fromBlocks_toBlocks (U * V)] at h₃
  simpa [S, Matrix.fromBlocks_multiply, Matrix.mul_assoc] using h₃

theorem rank_mul_of_mul_mul_self (D : Matrix m n K) (E : Matrix n m K) (h : D * E * D = D) :
    (D * E).rank = D.rank := by
  refine le_antisymm (rank_mul_le_left _ _) ?_
  calc D.rank = (D * E * D).rank := by rw [h]
    _ ≤ (D * E).rank := rank_mul_le_left _ _

theorem rank_add_rank_one_sub [DecidableEq m] (P : Matrix m m K) (hP : P * P = P) :
    P.rank + (1 - P).rank = Fintype.card m := by
  refine le_antisymm (Matrix.rank_add_rank_le_card_of_mul_eq_zero ?_) ?_
  · rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  · calc Fintype.card m = (1 : Matrix m m K).rank := (Matrix.rank_one).symm
      _ = (P + (1 - P)).rank := by congr 1; abel
      _ ≤ P.rank + (1 - P).rank := rank_add_le' _ _

theorem rank_fromBlocks_zero (A : Matrix m n K) (B : Matrix m' n' K) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  refine le_antisymm (rank_fromBlocks_zero_le A B) ?_
  obtain ⟨EA, hA⟩ := exists_mul_mul_self A
  obtain ⟨EB, hB⟩ := exists_mul_mul_self B
  have hM : Matrix.fromBlocks A 0 0 B * Matrix.fromBlocks EA 0 0 EB * Matrix.fromBlocks A 0 0 B =
      Matrix.fromBlocks A 0 0 B := by
    simp [Matrix.fromBlocks_multiply, hA, hB]
  have hME : Matrix.fromBlocks A 0 0 B * Matrix.fromBlocks EA 0 0 EB =
      Matrix.fromBlocks (A * EA) 0 0 (B * EB) := by
    simp [Matrix.fromBlocks_multiply]
  have hP₁ : (A * EA) * (A * EA) = A * EA := by rw [← Matrix.mul_assoc, hA]
  have hP₂ : (B * EB) * (B * EB) = B * EB := by rw [← Matrix.mul_assoc, hB]
  have hP : Matrix.fromBlocks (A * EA) 0 0 (B * EB) * Matrix.fromBlocks (A * EA) 0 0 (B * EB) =
      Matrix.fromBlocks (A * EA) 0 0 (B * EB) := by
    simp [Matrix.fromBlocks_multiply, hP₁, hP₂]
  have e₀ := rank_mul_of_mul_mul_self _ _ hM
  rw [hME] at e₀
  have e₁ := rank_add_rank_one_sub _ hP
  have e₂ := rank_add_rank_one_sub _ hP₁
  have e₃ := rank_add_rank_one_sub _ hP₂
  have e₄ : (1 - Matrix.fromBlocks (A * EA) 0 0 (B * EB)).rank ≤
      (1 - A * EA).rank + (1 - B * EB).rank := by
    have e : (1 : Matrix (m ⊕ m') (m ⊕ m') K) - Matrix.fromBlocks (A * EA) 0 0 (B * EB) =
        Matrix.fromBlocks (1 - A * EA) 0 0 (1 - B * EB) := by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    rw [e]
    exact rank_fromBlocks_zero_le (1 - A * EA) (1 - B * EB)
  rw [rank_mul_of_mul_mul_self _ _ hA] at e₂
  rw [rank_mul_of_mul_mul_self _ _ hB] at e₃
  rw [Fintype.card_sum] at e₁
  omega

theorem rank_le_fromBlocks (A : Matrix m n K) (B : Matrix m' n' K) (C : Matrix m n' K) :
    A.rank + B.rank ≤ (Matrix.fromBlocks A C 0 B).rank := by
  classical
  obtain ⟨E, hE⟩ := exists_mul_mul_self A
  have h : Matrix.fromBlocks A 0 0 B = Matrix.fromBlocks (A * E) 0 0 1 *
      Matrix.fromBlocks A C 0 B * Matrix.fromBlocks 1 (-(E * C)) 0 1 := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hE]
    simp [Matrix.mul_neg, ← Matrix.mul_assoc]
  rw [← rank_fromBlocks_zero, h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

omit [Fintype m] in
theorem exists_mul_eq_of_rank (G : Matrix m n K) :
    ∃ (Y : Matrix m (Fin G.rank) K) (B : Matrix (Fin G.rank) n K), G = Y * B := by
  classical
  let b := Module.finBasisOfFinrankEq K (LinearMap.range G.mulVecLin) rfl
  refine ⟨Matrix.of fun i j => (b j : m → K) i, Matrix.of fun j k =>
    b.repr ⟨G.mulVecLin (Pi.single k 1), LinearMap.mem_range_self _ _⟩ j, ?_⟩
  ext i k
  have h := congrArg (fun w : LinearMap.range G.mulVecLin => (w : m → K) i)
    (b.sum_repr ⟨G.mulVecLin (Pi.single k 1), LinearMap.mem_range_self _ _⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [show G i k = G.mulVecLin (Pi.single k 1) i by simp,
    Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem rank_frobenius (C : Matrix l m K) (D : Matrix m n K) (D' : Matrix n o K) :
    (C * D).rank + (D * D').rank ≤ D.rank + (C * D * D').rank := by
  classical
  have h₁ : Matrix.fromBlocks D (D * D') (C * D) 0 = Matrix.fromBlocks (1 : Matrix m m K) 0 C 1 *
      Matrix.fromBlocks D 0 0 (C * D * D') * Matrix.fromBlocks (1 : Matrix n n K) D' 0 (-1) := by
    simp only [Matrix.fromBlocks_multiply]
    simp
  have h₂ : (Matrix.fromBlocks D (D * D') (C * D) 0).rank ≤ D.rank + (C * D * D').rank := by
    rw [h₁, ← rank_fromBlocks_zero]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have h₃ : (Matrix.fromBlocks D (D * D') (C * D) 0).submatrix (Equiv.refl (m ⊕ l))
      (Equiv.sumComm o n) =
      Matrix.fromBlocks (D * D') D 0 (C * D) := by
    ext (i | i) (j | j) <;> rfl
  have h₄ := rank_le_fromBlocks (D * D') (C * D) D
  rw [← h₃, Matrix.rank_submatrix _ (Equiv.refl _) (Equiv.sumComm o n)] at h₄
  omega

theorem rank_mul_add_rank_mul_le (C : Matrix l m K) (D : Matrix m n K) (D' : Matrix n o K)
    (h : C * D * D' = 0) : (C * D).rank + (D * D').rank ≤ D.rank := by
  have h₁ := rank_frobenius C D D'
  rwa [h, Matrix.rank_zero, add_zero] at h₁

theorem rank_fromBlocks_zero₁₂ (B : Matrix m n' K) :
    (Matrix.fromBlocks (0 : Matrix m n K) B 0 (0 : Matrix m' n' K)).rank = B.rank := by
  have h : (Matrix.fromBlocks (0 : Matrix m n K) B 0 (0 : Matrix m' n' K)).submatrix
      (Equiv.refl (m ⊕ m')) (Equiv.sumComm n' n) = Matrix.fromBlocks B 0 0 0 := by
    ext (i | i) (j | j) <;> rfl
  rw [← Matrix.rank_submatrix _ (Equiv.refl _) (Equiv.sumComm n' n), h, rank_fromBlocks_zero,
    Matrix.rank_zero, add_zero]

end B0189.Pencil
