module

public import B0187.Rank.Sylvester

@[expose] public section

namespace B0187

noncomputable section

open Matrix Statements

universe u

variable {R : Type u} [Ring R]

def entryRank (r : RankFunction R) (x : R) : ℝ := r 1 1 (Matrix.of fun _ _ => x)

namespace Statements.IsSylvesterRank

variable {r : RankFunction R} (hr : IsSylvesterRank r)
include hr

theorem entryRank_nonneg (x : R) : 0 ≤ entryRank r x := hr.nonneg _ _ _

theorem entryRank_mul_le_left (x y : R) : entryRank r (x * y) ≤ entryRank r x := by
  have h : (Matrix.of fun _ _ => x * y : Matrix (Fin 1) (Fin 1) R) =
      (Matrix.of fun _ _ => x) * (Matrix.of fun _ _ => y) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [entryRank, h]
  exact hr.mul_le_left _ _ _ _ _

theorem entryRank_mul_le_right (x y : R) : entryRank r (x * y) ≤ entryRank r y := by
  have h : (Matrix.of fun _ _ => x * y : Matrix (Fin 1) (Fin 1) R) =
      (Matrix.of fun _ _ => x) * (Matrix.of fun _ _ => y) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [entryRank, h]
  exact hr.mul_le_right _ _ _ _ _

theorem entryRank_add_le (x y : R) : entryRank r (x + y) ≤ entryRank r x + entryRank r y := by
  have h : (Matrix.of fun _ _ => x + y : Matrix (Fin 1) (Fin 1) R) =
      (Matrix.of fun _ _ => x) + (Matrix.of fun _ _ => y) := by
    ext i j
    simp
  have := hr.rankOn_add_le (Matrix.of fun _ _ => x : Matrix (Fin 1) (Fin 1) R)
    (Matrix.of fun _ _ => y)
  rw [hr.rankOn_fin, hr.rankOn_fin, hr.rankOn_fin, ← h] at this
  exact this

theorem entryRank_neg (x : R) : entryRank r (-x) = entryRank r x := by
  have h : (Matrix.of fun _ _ => -x : Matrix (Fin 1) (Fin 1) R) =
      -(Matrix.of fun _ _ => x) := by
    ext i j
    simp
  have := hr.rankOn_neg (Matrix.of fun _ _ => x : Matrix (Fin 1) (Fin 1) R)
  rw [hr.rankOn_fin, hr.rankOn_fin, ← h] at this
  exact this

theorem entryRank_sub_le (x y : R) : entryRank r (x - y) ≤ entryRank r x + entryRank r y := by
  rw [sub_eq_add_neg, ← hr.entryRank_neg y]
  exact hr.entryRank_add_le _ _

theorem entryRank_zero : entryRank r (0 : R) = 0 := by
  have h : (Matrix.of fun _ _ => (0 : R) : Matrix (Fin 1) (Fin 1) R) = 0 := by
    ext i j
    simp
  rw [entryRank, h]
  exact hr.zero _ _

theorem entryRank_sum_le {ι : Type*} (s : Finset ι) (f : ι → R) :
    entryRank r (∑ i ∈ s, f i) ≤ ∑ i ∈ s, entryRank r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hr.entryRank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hr.entryRank_add_le _ _).trans (by linarith)

theorem entryRank_mul_sub_le (x x' y y' : R) :
    entryRank r (x * y - x' * y') ≤ entryRank r (x - x') + entryRank r (y - y') := by
  have h : x * y - x' * y' = (x - x') * y + x' * (y - y') := by noncomm_ring
  rw [h]
  exact (hr.entryRank_add_le _ _).trans
    (add_le_add (hr.entryRank_mul_le_left _ _) (hr.entryRank_mul_le_right _ _))

theorem entryRank_add_sub_le (x x' y y' : R) :
    entryRank r (x + y - (x' + y')) ≤ entryRank r (x - x') + entryRank r (y - y') := by
  rw [show x + y - (x' + y') = (x - x') + (y - y') by abel]
  exact hr.entryRank_add_le _ _

theorem rank_mul_rankOne_le {n : ℕ} (u : Matrix (Fin n) (Fin 1) R) (v : Matrix (Fin 1) (Fin n) R) :
    r n n (u * v) ≤ 1 :=
  (hr.mul_le_left _ _ _ _ _).trans (by simpa using hr.rank_le_cols u)

theorem rank_single_le {a b : ℕ} (i : Fin a) (j : Fin b) (x : R) :
    r a b (Matrix.single i j x) ≤ entryRank r x := by
  have h : (Matrix.single i j x : Matrix (Fin a) (Fin b) R) =
      (Matrix.single i (0 : Fin 1) (1 : R) * (Matrix.of fun _ _ => x)) *
        Matrix.single (0 : Fin 1) j (1 : R) := by
    ext k l
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
      simp [Matrix.mul_apply, Matrix.single_apply, hik, hjl]
  rw [h]
  exact (hr.mul_le_left _ _ _ _ _).trans (hr.mul_le_right _ _ _ _ _)

theorem rank_le_sum_entryRank {a b : ℕ} (M : Matrix (Fin a) (Fin b) R) :
    r a b M ≤ ∑ i, ∑ j, entryRank r (M i j) := by
  classical
  have h : M = ∑ i, ∑ j, Matrix.single i j (M i j) := Matrix.matrix_eq_sum_single M
  have e : r a b M = rankOn r (∑ i, ∑ j, Matrix.single i j (M i j)) := by
    rw [hr.rankOn_fin, ← h]
  rw [e]
  refine (hr.rankOn_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (hr.rankOn_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [hr.rankOn_fin]
  exact hr.rank_single_le i j _

theorem rank_le_rank_add_rank_sub {a b : ℕ} (M N : Matrix (Fin a) (Fin b) R) :
    r a b M ≤ r a b N + r a b (M - N) := by
  classical
  have h := hr.rankOn_add_le N (M - N)
  rw [add_sub_cancel, hr.rankOn_fin, hr.rankOn_fin, hr.rankOn_fin] at h
  exact h

theorem rank_sub_comm {a b : ℕ} (M N : Matrix (Fin a) (Fin b) R) :
    r a b (M - N) = r a b (N - M) := by
  classical
  have h := hr.rankOn_neg (M - N)
  rw [neg_sub, hr.rankOn_fin, hr.rankOn_fin] at h
  exact h.symm

end Statements.IsSylvesterRank

end

end B0187
