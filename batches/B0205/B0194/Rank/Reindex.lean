module

public import B0194.Rank.Subgroup
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public noncomputable section

namespace B0194

open Matrix

namespace SylvesterRank

variable {R : Type*} [Ring R] (ρ : SylvesterRank R)

theorem rank_submatrix_le {m n m' n' : ℕ} (A : Mat R m n) (f : Fin m' → Fin m)
    (g : Fin n' → Fin n) : ρ.rank (A.submatrix f g) ≤ ρ.rank A := by
  have h1 : A.submatrix f g = (1 : Mat R m m).submatrix f id * A.submatrix id g := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]
  have h2 : A.submatrix id g = A.submatrix id id * (1 : Mat R n n).submatrix id g := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one]
  calc ρ.rank (A.submatrix f g) ≤ ρ.rank (A.submatrix id g) := by
        rw [h1]
        exact ρ.rank_mul_le_right _ _
    _ ≤ ρ.rank (A.submatrix id id) := by
        rw [h2]
        exact ρ.rank_mul_le_left _ _
    _ = ρ.rank A := by rw [Matrix.submatrix_id_id]

theorem rank_submatrix_equiv {m n m' n' : ℕ} (A : Mat R m n) (e : Fin m' ≃ Fin m)
    (f : Fin n' ≃ Fin n) : ρ.rank (A.submatrix e f) = ρ.rank A := by
  refine le_antisymm (ρ.rank_submatrix_le _ _ _) ?_
  have h := ρ.rank_submatrix_le (A.submatrix e f) e.symm f.symm
  rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm,
    Matrix.submatrix_id_id] at h

theorem rank_one_eq (n : ℕ) : ρ.rank (1 : Mat R n n) = n := by
  induction n with
  | zero =>
    rw [show (1 : Mat R 0 0) = 0 from Matrix.ext fun i _ => i.elim0, ρ.rank_zero,
      Nat.cast_zero]
  | succ n ih =>
    have h : (1 : Mat R (n + 1) (n + 1)) = directSum (1 : Mat R n n) (1 : Mat R 1 1) := by
      rw [directSum, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
    rw [h, ρ.rank_directSum, ih, ρ.rank_one, Nat.cast_succ]

def rankOf {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ R) : ℝ :=
  ρ.rank (M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)

variable {ι κ μ ν ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype ι']
  [Fintype κ']

theorem rank_submatrix_eq_rankOf {a b : ℕ} (M : Matrix ι κ R) (e : Fin a ≃ ι) (f : Fin b ≃ κ) :
    ρ.rank (M.submatrix e f) = ρ.rankOf M := by
  have h : M.submatrix e f =
      (M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm).submatrix
        (e.trans (Fintype.equivFin ι)) (f.trans (Fintype.equivFin κ)) := by
    ext i j
    simp
  rw [h, ρ.rank_submatrix_equiv]
  rfl

theorem rankOf_submatrix_equiv (M : Matrix ι κ R) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    ρ.rankOf (M.submatrix e f) = ρ.rankOf M := by
  rw [rankOf, Matrix.submatrix_submatrix]
  exact ρ.rank_submatrix_eq_rankOf M ((Fintype.equivFin ι').symm.trans e)
    ((Fintype.equivFin κ').symm.trans f)

theorem rankOf_fin {m n : ℕ} (A : Mat R m n) : ρ.rankOf A = ρ.rank A := by
  have h := ρ.rank_submatrix_eq_rankOf A (Equiv.refl _) (Equiv.refl _)
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at h
  exact h.symm

theorem rankOf_mul_le_left (M : Matrix ι κ R) (N : Matrix κ μ R) :
    ρ.rankOf (M * N) ≤ ρ.rankOf M := by
  rw [rankOf, rankOf, Matrix.submatrix_mul _ _ _ (Fintype.equivFin κ).symm _
    (Fintype.equivFin κ).symm.bijective]
  exact ρ.rank_mul_le_left _ _

theorem rankOf_mul_le_right (M : Matrix ι κ R) (N : Matrix κ μ R) :
    ρ.rankOf (M * N) ≤ ρ.rankOf N := by
  rw [rankOf, rankOf, Matrix.submatrix_mul _ _ _ (Fintype.equivFin κ).symm _
    (Fintype.equivFin κ).symm.bijective]
  exact ρ.rank_mul_le_right _ _

theorem rankOf_one [DecidableEq ι] : ρ.rankOf (1 : Matrix ι ι R) = Fintype.card ι := by
  rw [rankOf, Matrix.submatrix_one_equiv]
  exact ρ.rank_one_eq _

theorem upperTriangular_eq_submatrix (A : Matrix ι κ R) (C : Matrix ι μ R)
    (B : Matrix ν μ R) :
    upperTriangular (A.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
        (C.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin μ).symm)
        (B.submatrix (Fintype.equivFin ν).symm (Fintype.equivFin μ).symm) =
      (fromBlocks A C 0 B).submatrix
        (finSumFinEquiv.symm.trans
          (Equiv.sumCongr (Fintype.equivFin ι).symm (Fintype.equivFin ν).symm))
        (finSumFinEquiv.symm.trans
          (Equiv.sumCongr (Fintype.equivFin κ).symm (Fintype.equivFin μ).symm)) := by
  calc _ = ((fromBlocks A C 0 B).submatrix
          (Sum.map (Fintype.equivFin ι).symm (Fintype.equivFin ν).symm)
          (Sum.map (Fintype.equivFin κ).symm (Fintype.equivFin μ).symm)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
        rw [Matrix.fromBlocks_submatrix_sumMap]
        rfl
    _ = _ := by
        rw [Matrix.submatrix_submatrix]
        rfl

theorem rankOf_le_fromBlocks (A : Matrix ι κ R) (C : Matrix ι μ R) (B : Matrix ν μ R) :
    ρ.rankOf A + ρ.rankOf B ≤ ρ.rankOf (fromBlocks A C 0 B) := by
  rw [← ρ.rank_submatrix_eq_rankOf (fromBlocks A C 0 B)
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFin ι).symm (Fintype.equivFin ν).symm))
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFin κ).symm (Fintype.equivFin μ).symm)),
    ← upperTriangular_eq_submatrix]
  exact ρ.le_rank_upperTriangular _ _ _

theorem rankOf_fromBlocks_diagonal (A : Matrix ι κ R) (B : Matrix ν μ R) :
    ρ.rankOf (fromBlocks A 0 0 B) = ρ.rankOf A + ρ.rankOf B := by
  rw [← ρ.rank_submatrix_eq_rankOf (fromBlocks A 0 0 B)
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFin ι).symm (Fintype.equivFin ν).symm))
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFin κ).symm (Fintype.equivFin μ).symm)),
    ← upperTriangular_eq_submatrix]
  exact ρ.rank_directSum _ _

theorem rankOf_add_rankOf_fromRows_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [DecidableEq ν] (A : Matrix μ ν R) (C : Matrix α β R) (L : Matrix ν β R)
    (L' : Matrix μ α R) (h : A * L = L' * C) :
    ρ.rankOf A + ρ.rankOf (fromRows C L) ≤ ρ.rankOf C + Fintype.card ν := by
  have hX : fromBlocks (fromRows C L) (fromRows (0 : Matrix α ν R) 1) 0 A =
      fromRows (1 : Matrix (α ⊕ ν) (α ⊕ ν) R) (fromCols (-L') A) * fromBlocks C 0 L 1 := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.fromCols_mul_fromBlocks, Matrix.neg_mul, h,
      neg_add_cancel, Matrix.mul_zero, Matrix.mul_one, zero_add]
    ext ((i | i) | i) (j | j) <;> rfl
  have hZ : fromBlocks C 0 L (1 : Matrix ν ν R) =
      fromBlocks C 0 0 (1 : Matrix ν ν R) * fromBlocks (1 : Matrix β β R) 0 L 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp
  have h1 := ρ.rankOf_le_fromBlocks (fromRows C L) (fromRows (0 : Matrix α ν R) 1) A
  have h2 : ρ.rankOf (fromBlocks (fromRows C L) (fromRows (0 : Matrix α ν R) 1) 0 A) ≤
      ρ.rankOf (fromBlocks C 0 L (1 : Matrix ν ν R)) := by
    rw [hX]
    exact ρ.rankOf_mul_le_right _ _
  have h3 : ρ.rankOf (fromBlocks C 0 L (1 : Matrix ν ν R)) ≤
      ρ.rankOf (fromBlocks C 0 0 (1 : Matrix ν ν R)) := by
    rw [hZ]
    exact ρ.rankOf_mul_le_left _ _
  rw [ρ.rankOf_fromBlocks_diagonal, ρ.rankOf_one] at h3
  linarith

end SylvesterRank

end B0194
