module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0062

open Matrix Module

section

variable {m n k : Type*} [Fintype m] [Fintype n] [Field k]

omit [Fintype m] in
theorem rank_add_le (A B : Matrix m n k) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_neg_le (A : Matrix m n k) : (-A).rank ≤ A.rank := by
  classical
  have h : -A = (-1 : Matrix m m k) * A := by rw [Matrix.neg_mul, Matrix.one_mul]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

theorem rank_neg (A : Matrix m n k) : (-A).rank = A.rank :=
  le_antisymm (rank_neg_le A) (by simpa using rank_neg_le (-A))

theorem rank_sub_comm (A B : Matrix m n k) : (A - B).rank = (B - A).rank := by
  rw [← rank_neg, neg_sub]

omit [Fintype m] in
theorem rank_sub_le_sub_add (A B C : Matrix m n k) :
    (A - C).rank ≤ (A - B).rank + (B - C).rank := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact rank_add_le _ _

theorem rank_smul_le (c : k) (A : Matrix m n k) : (c • A).rank ≤ A.rank := by
  classical
  have h : c • A = Matrix.diagonal (fun _ => c) * A := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

omit [Fintype m] in
theorem rank_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix m n k) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem rank_le_card_of_cols (A : Matrix m n k) (S : Finset n)
    (h : ∀ j ∉ S, ∀ i, A i j = 0) : A.rank ≤ S.card := by
  rw [← Matrix.rank_transpose]
  refine Matrix.rank_le_card_of_support_subset _ S ?_
  intro j hj
  rw [Function.mem_support] at hj
  by_contra hjS
  exact hj (funext fun i => h j hjS i)

omit [Fintype m] in
theorem card_le_rank_of_diag (A : Matrix m n k) (X : Finset n) (ρ : n → m)
    (hdiag : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → A (ρ x') x = 0) (hne : ∀ x ∈ X, A (ρ x) x ≠ 0) :
    X.card ≤ A.rank := by
  classical
  have hB : A.submatrix (fun x : X => ρ x) (fun x : X => (x : n)) =
      Matrix.diagonal fun x : X => A (ρ x) x := by
    ext x x'
    by_cases hxx : x = x'
    · subst hxx
      simp
    · rw [Matrix.diagonal_apply_ne _ hxx, Matrix.submatrix_apply]
      exact hdiag x' x'.2 x x.2 (fun h => hxx (Subtype.ext h.symm))
  have h1 := Matrix.rank_submatrix_le A (fun x : X => ρ x) (fun x : X => (x : n))
  rw [hB, Matrix.rank_diagonal] at h1
  calc X.card = Fintype.card {x : X // A (ρ x) x ≠ 0} := by
        rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun (x : X) _ => hne x.1 x.2),
          Finset.card_univ, Fintype.card_coe]
    _ ≤ _ := h1

end

end B0062
