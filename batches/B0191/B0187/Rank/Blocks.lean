module

public import B0187.Rank.Entry

@[expose] public section

namespace B0187

noncomputable section

open Matrix Statements

universe u v

variable {R : Type u} [Ring R]

section Maps

variable {S : Type v} [Ring S]

theorem directSum_map (f : R →+* S) {m n s t : ℕ} (X : Matrix (Fin m) (Fin n) R)
    (Y : Matrix (Fin s) (Fin t) R) :
    (directSum X Y).map f = directSum (X.map f) (Y.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [directSum]

theorem upperTriangular_map (f : R →+* S) {m n s t : ℕ} (X : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin m) (Fin t) R) (Y : Matrix (Fin s) (Fin t) R) :
    (upperTriangular X C Y).map f = upperTriangular (X.map f) (C.map f) (Y.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [upperTriangular]

theorem isSylvesterRank_comap (f : R →+* S) {r : RankFunction S} (hr : IsSylvesterRank r) :
    IsSylvesterRank (RankFunction.comap f r) where
  nonneg m n X := hr.nonneg _ _ _
  zero m n := by
    simp only [RankFunction.comap, Matrix.map_zero _ (map_zero f)]
    exact hr.zero m n
  one := by
    simp only [RankFunction.comap, Matrix.map_one _ (map_zero f) (map_one f)]
    exact hr.one
  mul_le_left l m n X Y := by
    simp only [RankFunction.comap, Matrix.map_mul]
    exact hr.mul_le_left _ _ _ _ _
  mul_le_right l m n X Y := by
    simp only [RankFunction.comap, Matrix.map_mul]
    exact hr.mul_le_right _ _ _ _ _
  rank_directSum m n s t X Y := by
    simp only [RankFunction.comap, directSum_map]
    exact hr.rank_directSum _ _ _ _ _ _
  le_rank_upperTriangular m n s t X C Y := by
    simp only [RankFunction.comap, upperTriangular_map]
    exact hr.le_rank_upperTriangular _ _ _ _ _ _ _

end Maps

theorem blockExpand_mul {q a b c : ℕ} (X : Matrix (Fin a) (Fin b) (Matrix (Fin q) (Fin q) R))
    (Y : Matrix (Fin b) (Fin c) (Matrix (Fin q) (Fin q) R)) :
    blockExpand (X * Y) = blockExpand X * blockExpand Y := by
  ext i j
  simp only [blockExpand, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]

theorem blockExpand_sub {q a b : ℕ} (X Y : Matrix (Fin a) (Fin b) (Matrix (Fin q) (Fin q) R)) :
    blockExpand (X - Y) = blockExpand X - blockExpand Y := by
  ext i j
  simp [blockExpand]

theorem blockExpand_zero {q a b : ℕ} :
    blockExpand (0 : Matrix (Fin a) (Fin b) (Matrix (Fin q) (Fin q) R)) = 0 := by
  ext i j
  simp [blockExpand]

theorem blockExpand_one {q a : ℕ} :
    blockExpand (1 : Matrix (Fin a) (Fin a) (Matrix (Fin q) (Fin q) R)) = 1 := by
  ext i j
  obtain ⟨⟨s, α⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨t, β⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [blockExpand, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.one_apply,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  by_cases h₁ : s = t
  · subst h₁
    by_cases h₂ : α = β
    · subst h₂
      simp
    · simp [h₂]
  · simp [h₁]

def blockSumEquiv (m s q : ℕ) : Fin (m * q) ⊕ Fin (s * q) ≃ Fin ((m + s) * q) :=
  (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
    ((Equiv.sumProdDistrib _ _ _).symm.trans
      ((Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv))

theorem blockExpand_directSum {q m n s t : ℕ}
    (X : Matrix (Fin m) (Fin n) (Matrix (Fin q) (Fin q) R))
    (Y : Matrix (Fin s) (Fin t) (Matrix (Fin q) (Fin q) R)) :
    (blockExpand (directSum X Y)).submatrix (blockSumEquiv m s q) (blockSumEquiv n t q) =
      fromBlocks (blockExpand X) 0 0 (blockExpand Y) := by
  ext (i | i) (j | j) <;>
    simp [blockExpand, directSum, blockSumEquiv, -finProdFinEquiv_symm_apply]

theorem blockExpand_upperTriangular {q m n s t : ℕ}
    (X : Matrix (Fin m) (Fin n) (Matrix (Fin q) (Fin q) R))
    (C : Matrix (Fin m) (Fin t) (Matrix (Fin q) (Fin q) R))
    (Y : Matrix (Fin s) (Fin t) (Matrix (Fin q) (Fin q) R)) :
    (blockExpand (upperTriangular X C Y)).submatrix (blockSumEquiv m s q)
      (blockSumEquiv n t q) = fromBlocks (blockExpand X) (blockExpand C) 0 (blockExpand Y) := by
  ext (i | i) (j | j) <;>
    simp [blockExpand, upperTriangular, blockSumEquiv, -finProdFinEquiv_symm_apply]

theorem blockExpand_diagonal {q a b : ℕ} (X : Matrix (Fin a) (Fin b) R) :
    blockExpand (X.map fun x => Matrix.diagonal fun _ : Fin q => x) =
      (blockDiagonal fun _ : Fin q => X).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext i j
  simp only [blockExpand, Matrix.of_apply, Matrix.map_apply, Matrix.diagonal_apply,
    Matrix.submatrix_apply, blockDiagonal_apply]

namespace Statements.IsSylvesterRank

variable {r : RankFunction R} (hr : IsSylvesterRank r)
include hr

theorem le_rankOn_fromBlocks {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] (X : Matrix ι κ R) (C : Matrix ι κ' R) (Y : Matrix ι' κ' R) :
    rankOn r X + rankOn r Y ≤ rankOn r (fromBlocks X C 0 Y) := by
  have h : fromBlocks (X.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
      (C.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ').symm) 0
      (Y.submatrix (Fintype.equivFin ι').symm (Fintype.equivFin κ').symm) =
      (fromBlocks X C 0 Y).submatrix
        (Equiv.sumCongr (Fintype.equivFin ι).symm (Fintype.equivFin ι').symm)
        (Equiv.sumCongr (Fintype.equivFin κ).symm (Fintype.equivFin κ').symm) := by
    ext (i | i) (j | j) <;> simp
  have key := hr.le_rank_upperTriangular _ _ _ _
    (X.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
    (C.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ').symm)
    (Y.submatrix (Fintype.equivFin ι').symm (Fintype.equivFin κ').symm)
  rw [upperTriangular, h, Matrix.submatrix_submatrix] at key
  rw [hr.rankOn_eq (fromBlocks X C 0 Y)
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFin ι).symm (Fintype.equivFin ι').symm))
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFin κ).symm (Fintype.equivFin κ').symm))]
  exact key

theorem rank_blockExpand_directSum {q m n s t : ℕ}
    (X : Matrix (Fin m) (Fin n) (Matrix (Fin q) (Fin q) R))
    (Y : Matrix (Fin s) (Fin t) (Matrix (Fin q) (Fin q) R)) :
    r ((m + s) * q) ((n + t) * q) (blockExpand (directSum X Y)) =
      r (m * q) (n * q) (blockExpand X) + r (s * q) (t * q) (blockExpand Y) := by
  rw [← hr.rankOn_fin (blockExpand (directSum X Y)),
    ← hr.rankOn_submatrix_equiv _ (blockSumEquiv m s q) (blockSumEquiv n t q),
    blockExpand_directSum, hr.rankOn_fromBlocks_zero, hr.rankOn_fin, hr.rankOn_fin]

theorem le_rank_blockExpand_upperTriangular {q m n s t : ℕ}
    (X : Matrix (Fin m) (Fin n) (Matrix (Fin q) (Fin q) R))
    (C : Matrix (Fin m) (Fin t) (Matrix (Fin q) (Fin q) R))
    (Y : Matrix (Fin s) (Fin t) (Matrix (Fin q) (Fin q) R)) :
    r (m * q) (n * q) (blockExpand X) + r (s * q) (t * q) (blockExpand Y) ≤
      r ((m + s) * q) ((n + t) * q) (blockExpand (upperTriangular X C Y)) := by
  rw [← hr.rankOn_fin (blockExpand (upperTriangular X C Y)),
    ← hr.rankOn_submatrix_equiv _ (blockSumEquiv m s q) (blockSumEquiv n t q),
    blockExpand_upperTriangular, ← hr.rankOn_fin (blockExpand X),
    ← hr.rankOn_fin (blockExpand Y)]
  exact hr.le_rankOn_fromBlocks _ _ _

theorem rank_blockExpand_diagonal {q a b : ℕ} (X : Matrix (Fin a) (Fin b) R) :
    r (a * q) (b * q) (blockExpand (X.map fun x => Matrix.diagonal fun _ : Fin q => x)) =
      q * r a b X := by
  rw [blockExpand_diagonal, ← hr.rankOn_eq, hr.rankOn_blockDiagonal, hr.rankOn_fin]
  simp

theorem rank_blockExpand_le {q a b : ℕ} (X : Matrix (Fin a) (Fin b) (Matrix (Fin q) (Fin q) R)) :
    r (a * q) (b * q) (blockExpand X) ≤ ∑ s, ∑ t, r q q (X s t) := by
  classical
  let L : Fin a → Matrix (Fin a × Fin q) (Fin q) R := fun s =>
    Matrix.of fun p γ => if p.1 = s then (1 : Matrix (Fin q) (Fin q) R) p.2 γ else 0
  let K : Fin b → Matrix (Fin q) (Fin b × Fin q) R := fun t =>
    Matrix.of fun γ p => if p.1 = t then (1 : Matrix (Fin q) (Fin q) R) γ p.2 else 0
  have hL : ∀ s (Y : Matrix (Fin q) (Fin q) R) p β, (L s * Y) p β = if p.1 = s then Y p.2 β
      else 0 := by
    intro s Y p β
    by_cases h : p.1 = s <;> simp [L, h, Matrix.mul_apply, Matrix.one_apply]
  have hK : ∀ t (Y : Matrix (Fin a × Fin q) (Fin q) R) α p,
      (Y * K t) α p = if p.1 = t then Y α p.2 else 0 := by
    intro t Y α p
    by_cases h : p.1 = t <;> simp [K, h, Matrix.mul_apply, Matrix.one_apply]
  have hsum : (blockExpand X).submatrix finProdFinEquiv finProdFinEquiv =
      ∑ s, ∑ t, L s * X s t * K t := by
    ext ⟨s', α⟩ ⟨t', β⟩
    simp only [Matrix.sum_apply, Matrix.submatrix_apply, blockExpand, Matrix.of_apply,
      Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single s', Finset.sum_eq_single t']
    · rw [hK, hL]
      simp
    · intro t _ ht
      rw [hK]
      simp [Ne.symm ht]
    · simp
    · intro s _ hs
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [hK, hL]
      simp [Ne.symm hs]
    · simp
  rw [← hr.rankOn_fin (blockExpand X),
    ← hr.rankOn_submatrix_equiv _ finProdFinEquiv finProdFinEquiv, hsum]
  refine (hr.rankOn_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  refine (hr.rankOn_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [← hr.rankOn_fin (X s t)]
  exact (hr.rankOn_mul_le_left _ _).trans (hr.rankOn_mul_le_right _ _)

end Statements.IsSylvesterRank

end

end B0187
