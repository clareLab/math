module

public import B0194.Rank.RelativeRankSum
public import B0194.Rank.ProjectedImage

@[expose] public noncomputable section

namespace B0194

open Matrix InvariantSubspace
open scoped Classical

variable {ι κ μ ν α β : Type*}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype α] [Fintype β]

namespace SylvesterRank

variable {R : Type*} [Ring R] (p : SylvesterRank R)

theorem rankOf_mul_fromCols_le (C : Matrix α ν R) (D : Matrix α β R) (M : Matrix ν κ R) :
    p.rankOf M + p.rankOf (fromCols C D) ≤
      p.rankOf (fromCols (C * M) D) + Fintype.card ν := by
  let L := fromBlocks M 0 0 (1 : Matrix β β R)
  let N := fromCols (C * M) D
  have he : fromCols C D * L = (1 : Matrix α α R) * N := by
    simp [L, N, fromCols_mul_fromBlocks]
  have h := p.rankOf_add_rankOf_fromRows_le _ _ _ _ he
  have hu : p.rankOf L ≤ p.rankOf (fromRows N L) := by
    have hh := p.rankOf_mul_le_right
      (fromCols (0 : Matrix (ν ⊕ β) α R) (1 : Matrix (ν ⊕ β) (ν ⊕ β) R)) (fromRows N L)
    rwa [fromCols_mul_fromRows, Matrix.zero_mul, zero_add, Matrix.one_mul] at hh
  unfold L at hu
  rw [rankOf_fromBlocks_diagonal, rankOf_one] at hu
  rw [Fintype.card_sum, Nat.cast_add] at h
  change _ ≤ p.rankOf N + _
  linarith

theorem rankOf_le_ppLength_add_relativeRank (A : Matrix ι κ R) (B : Matrix ι μ R)
    (C : Matrix α ν R) (D : Matrix α β R) (M : Matrix ν κ R) :
    p.rankOf M ≤ Fintype.card κ - p.ppLength A B + p.ppLength C D +
      p.relativeRank (fromCols A B) D (fromCols (C * M) 0) := by
  let e := (Equiv.sumAssoc β κ μ).symm.trans
    ((Equiv.sumComm (β ⊕ κ) μ).trans (Equiv.sumCongr (Equiv.refl μ) (Equiv.sumComm β κ)))
  let Z := fromBlocks B (fromCols A (0 : Matrix ι β R)) 0 (fromCols (C * M) D)
  have he : fromBlocks D (fromCols (C * M) (0 : Matrix α μ R)) 0 (fromCols A B) =
      Z.submatrix (Equiv.sumComm α ι) e := by
    ext (i | i) (j | (j | j)) <;> rfl
  have hz : p.rankOf B + p.rankOf (fromCols (C * M) D) ≤ p.rankOf Z :=
    p.rankOf_le_fromBlocks _ _ _
  unfold ppLength relativeRank
  rw [he, rankOf_submatrix_equiv]
  linarith [p.rankOf_mul_fromCols_le C D M]

end SylvesterRank

variable {G : Type*} [Group G]

theorem relativeRank_projectedKernel (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) (C : Matrix α ν (MonoidAlgebra ℂ G))
    (D : Matrix α β (MonoidAlgebra ℂ G)) (M : Matrix ν κ (MonoidAlgebra ℂ G)) :
    (vnRankSylvester G).relativeRank (fromCols A B) D (fromCols (C * M) 0) =
      dim (projectedKernel A B) - dim (projectedKernel A B ⊓
        comapInv (convolveCLM M) (convolveCLM_commutes M) (projectedKernel C D)) := by
  let e := (Equiv.sumComm β (κ ⊕ μ)).trans (Equiv.sumAssoc κ μ β)
  have he : fromBlocks D (fromCols (C * M) (0 : Matrix α μ _)) 0 (fromCols A B) =
      (fromCols (fromRows A (C * M)) (fromBlocks B 0 0 D)).submatrix (Equiv.sumComm α ι) e := by
    ext (i | i) (j | (j | j)) <;> rfl
  rw [SylvesterRank.relativeRank, he, SylvesterRank.rankOf_submatrix_equiv,
    rankOf_vnRankSylvester, rankOf_vnRankSylvester, rankOf_vnRankSylvester, vnRank_stacked,
    comapInv_projectedKernel, dim_projectedKernel A B, SylvesterRank.ppLength,
    rankOf_vnRankSylvester, rankOf_vnRankSylvester]
  ring

end B0194
