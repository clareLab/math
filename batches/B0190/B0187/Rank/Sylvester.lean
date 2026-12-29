module

public import B0187.Statements.Definitions
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Block

@[expose] public section

namespace B0187

noncomputable section

open Matrix Statements

universe u

variable {R : Type u} [Ring R]

theorem submatrix_eq_mul_mul {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) R) (f : Fin p → Fin m)
    (g : Fin q → Fin n) :
    A.submatrix f g = (1 : Matrix (Fin m) (Fin m) R).submatrix f id * A *
      (1 : Matrix (Fin n) (Fin n) R).submatrix id g := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem directSum_one (m s : ℕ) :
    directSum (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin s) (Fin s) R) = 1 := by
  rw [directSum, Matrix.fromBlocks_one]
  exact Matrix.submatrix_one_equiv _

namespace Statements.IsSylvesterRank

variable {r : RankFunction R} (hr : IsSylvesterRank r)
include hr

theorem rank_submatrix_le {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) R) (f : Fin p → Fin m)
    (g : Fin q → Fin n) : r p q (A.submatrix f g) ≤ r m n A := by
  rw [submatrix_eq_mul_mul]
  exact (hr.mul_le_left _ _ _ _ _).trans (hr.mul_le_right _ _ _ _ _)

theorem rank_submatrix_equiv {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) R) (f : Fin p ≃ Fin m)
    (g : Fin q ≃ Fin n) : r p q (A.submatrix f g) = r m n A := by
  refine le_antisymm (hr.rank_submatrix_le A f g) ?_
  have h := hr.rank_submatrix_le (A.submatrix f g) f.symm g.symm
  simpa [Matrix.submatrix_submatrix] using h

theorem rank_one_eq (n : ℕ) : r n n (1 : Matrix (Fin n) (Fin n) R) = n := by
  induction n with
  | zero =>
    have h : (1 : Matrix (Fin 0) (Fin 0) R) = 0 := Matrix.ext fun i _ => i.elim0
    rw [h, hr.zero]
    simp
  | succ n ih =>
    rw [← directSum_one n 1, hr.rank_directSum, ih, hr.one]
    push_cast
    ring

theorem rank_le_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : r m n A ≤ n := by
  simpa [hr.rank_one_eq] using hr.mul_le_right m n n A (1 : Matrix (Fin n) (Fin n) R)

theorem rank_le_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : r m n A ≤ m := by
  simpa [hr.rank_one_eq] using hr.mul_le_left m m n (1 : Matrix (Fin m) (Fin m) R) A

end Statements.IsSylvesterRank

def rankOn (r : RankFunction R) {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ R) : ℝ :=
  r (Fintype.card ι) (Fintype.card κ) (M.submatrix (Fintype.equivFin ι).symm
    (Fintype.equivFin κ).symm)

def sumProdOptionEquiv (ι o : Type*) : ι ⊕ (ι × o) ≃ ι × Option o where
  toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
  invFun p := match p.2 with
    | none => Sum.inl p.1
    | some a => Sum.inr (p.1, a)
  left_inv := by rintro (i | ⟨i, a⟩) <;> rfl
  right_inv := by rintro ⟨i, _ | a⟩ <;> rfl

namespace Statements.IsSylvesterRank

variable {r : RankFunction R} (hr : IsSylvesterRank r)
include hr

variable {ι κ ι' κ' μ : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ]

theorem rankOn_eq {m n : ℕ} (M : Matrix ι κ R) (e₁ : Fin m ≃ ι) (e₂ : Fin n ≃ κ) :
    rankOn r M = r m n (M.submatrix e₁ e₂) := by
  have h : M.submatrix e₁ e₂ =
      (M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm).submatrix
        (e₁.trans (Fintype.equivFin ι)) (e₂.trans (Fintype.equivFin κ)) := by
    ext i j
    simp
  rw [h, hr.rank_submatrix_equiv]
  rfl

theorem rankOn_submatrix_equiv (M : Matrix ι κ R) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    rankOn r (M.submatrix e₁ e₂) = rankOn r M :=
  (hr.rankOn_eq M ((Fintype.equivFin ι').symm.trans e₁)
    ((Fintype.equivFin κ').symm.trans e₂)).symm

theorem rankOn_fin {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) : rankOn r M = r m n M :=
  (hr.rankOn_eq M (Equiv.refl _) (Equiv.refl _)).trans (by simp)

theorem rankOn_nonneg (M : Matrix ι κ R) : 0 ≤ rankOn r M := hr.nonneg _ _ _

theorem rankOn_zero : rankOn r (0 : Matrix ι κ R) = 0 := by
  have h : (0 : Matrix ι κ R).submatrix (Fintype.equivFin ι).symm
      (Fintype.equivFin κ).symm = 0 := by
    ext i j
    simp
  rw [rankOn, h]
  exact hr.zero _ _

theorem rankOn_mul_le_left (A : Matrix ι κ R) (B : Matrix κ μ R) :
    rankOn r (A * B) ≤ rankOn r A := by
  rw [rankOn, rankOn, ← Matrix.submatrix_mul_equiv A B _ (Fintype.equivFin κ).symm _]
  exact hr.mul_le_left _ _ _ _ _

theorem rankOn_mul_le_right (A : Matrix ι κ R) (B : Matrix κ μ R) :
    rankOn r (A * B) ≤ rankOn r B := by
  rw [rankOn, rankOn, ← Matrix.submatrix_mul_equiv A B _ (Fintype.equivFin κ).symm _]
  exact hr.mul_le_right _ _ _ _ _

theorem rankOn_fromBlocks_zero (A : Matrix ι κ R) (B : Matrix ι' κ' R) :
    rankOn r (fromBlocks A 0 0 B) = rankOn r A + rankOn r B := by
  have h : fromBlocks (A.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm) 0 0
      (B.submatrix (Fintype.equivFin ι').symm (Fintype.equivFin κ').symm) =
      (fromBlocks A 0 0 B).submatrix
        (Equiv.sumCongr (Fintype.equivFin ι).symm (Fintype.equivFin ι').symm)
        (Equiv.sumCongr (Fintype.equivFin κ).symm (Fintype.equivFin κ').symm) := by
    ext (i | i) (j | j) <;> simp
  rw [hr.rankOn_eq (fromBlocks A 0 0 B)
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFin ι).symm (Fintype.equivFin ι').symm))
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFin κ).symm (Fintype.equivFin κ').symm)),
    rankOn, rankOn, ← hr.rank_directSum, directSum, h, Matrix.submatrix_submatrix]
  rfl

theorem rankOn_mul_of_inverse [DecidableEq ι] [DecidableEq κ] (P : Matrix ι ι R)
    (M : Matrix ι κ R) (Q : Matrix κ κ R) (P' : Matrix ι ι R) (Q' : Matrix κ κ R)
    (hP : P' * P = 1) (hQ : Q * Q' = 1) : rankOn r (P * M * Q) = rankOn r M := by
  refine le_antisymm ((hr.rankOn_mul_le_left _ _).trans (hr.rankOn_mul_le_right _ _)) ?_
  have h : M = P' * (P * M * Q) * Q' := by
    rw [Matrix.mul_assoc P' (P * M * Q) Q', Matrix.mul_assoc (P * M) Q Q', hQ, Matrix.mul_one,
      ← Matrix.mul_assoc, hP, Matrix.one_mul]
  calc rankOn r M = rankOn r (P' * (P * M * Q) * Q') := by rw [← h]
    _ ≤ rankOn r (P * M * Q) := (hr.rankOn_mul_le_left _ _).trans (hr.rankOn_mul_le_right _ _)

theorem rankOn_add_le [DecidableEq ι] [DecidableEq κ] (P Q : Matrix ι κ R) :
    rankOn r (P + Q) ≤ rankOn r P + rankOn r Q := by
  have e : P + Q = fromCols (1 : Matrix ι ι R) 1 * fromBlocks P 0 0 Q *
      fromRows (1 : Matrix κ κ R) 1 := by
    rw [← fromRows_fromCols_eq_fromBlocks, fromCols_mul_fromRows, Matrix.one_mul,
      Matrix.one_mul, Matrix.add_mul, fromCols_mul_fromRows, fromCols_mul_fromRows]
    simp
  rw [e, ← hr.rankOn_fromBlocks_zero]
  exact (hr.rankOn_mul_le_left _ _).trans (hr.rankOn_mul_le_right _ _)

theorem rankOn_neg [DecidableEq ι] (P : Matrix ι κ R) : rankOn r (-P) = rankOn r P := by
  have h₁ : -P = (-1 : Matrix ι ι R) * P := by rw [Matrix.neg_mul, Matrix.one_mul]
  have h₂ : P = (-1 : Matrix ι ι R) * -P := by rw [Matrix.neg_mul, Matrix.one_mul, neg_neg]
  refine le_antisymm ?_ ?_
  · rw [h₁]
    exact hr.rankOn_mul_le_right _ _
  · conv_lhs => rw [h₂]
    exact hr.rankOn_mul_le_right _ _

theorem rankOn_sum_le [DecidableEq ι] [DecidableEq κ] {o : Type*} (s : Finset o)
    (P : o → Matrix ι κ R) : rankOn r (∑ δ ∈ s, P δ) ≤ ∑ δ ∈ s, rankOn r (P δ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hr.rankOn_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hr.rankOn_add_le _ _).trans (by linarith)

theorem rankOn_blockDiagonal_option {o : Type*} [Fintype o] [DecidableEq o]
    (M : Option o → Matrix ι κ R) :
    rankOn r (blockDiagonal M) =
      rankOn r (M none) + rankOn r (blockDiagonal fun a => M (some a)) := by
  have e : (blockDiagonal M).submatrix (sumProdOptionEquiv ι o) (sumProdOptionEquiv κ o) =
      fromBlocks (M none) 0 0 (blockDiagonal fun a => M (some a)) := by
    ext (i | ⟨i, a⟩) (j | ⟨j, b⟩) <;> simp [blockDiagonal_apply, sumProdOptionEquiv]
  rw [← hr.rankOn_submatrix_equiv (blockDiagonal M) (sumProdOptionEquiv ι o)
    (sumProdOptionEquiv κ o), e, hr.rankOn_fromBlocks_zero]

theorem rankOn_blockDiagonal (q : ℕ) (M : Fin q → Matrix ι κ R) :
    rankOn r (blockDiagonal M) = ∑ δ, rankOn r (M δ) := by
  induction q with
  | zero =>
    have h : blockDiagonal M = 0 := by
      ext ⟨i, a⟩
      exact a.elim0
    rw [h, hr.rankOn_zero]
    simp
  | succ q ih =>
    have h : blockDiagonal M = (blockDiagonal (M ∘ (finSuccEquiv q).symm)).submatrix
        (Equiv.prodCongr (Equiv.refl ι) (finSuccEquiv q))
        (Equiv.prodCongr (Equiv.refl κ) (finSuccEquiv q)) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [blockDiagonal_apply, (finSuccEquiv q).injective.eq_iff]
    rw [h, hr.rankOn_submatrix_equiv, hr.rankOn_blockDiagonal_option, Fin.sum_univ_succ]
    congr 1
    simp [ih]

end Statements.IsSylvesterRank

end

end B0187
