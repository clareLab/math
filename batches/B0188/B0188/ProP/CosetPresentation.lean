module

public import B0188.ProP.CosetRelations
public import B0188.ProP.CosetSplitting

@[expose] public section

open B0176 B0183

namespace B0188

open Matrix MonoidAlgebra

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k : Type u} [Field k] {a b : ℕ} (H : Subgroup G) (ho : IsOpen (H : Set G))
  [CompactSpace H] (e : Fin H.index ≃ G ⧸ H) (ch : SeparatingChain G)
  {T : Mat (completedGroupAlgebra G k) a b} (j : Fin H.index)
  (P : Mat (completedGroupAlgebra H k) (a * H.index) b)
  (M : Mat (completedGroupAlgebra H k) b (b * H.index))
  (hi : ∀ n, Function.Injective (fun X : Mat (completedGroupAlgebra H k) b n => P * X))
  (ht : IsCosetRestriction H e T (P * M))
  (hp : P = (P * M).submatrix id (fun l => finProdFinEquiv (l, j)))

include hi hp ht ch ho in
theorem exists_coset_presentation :
    ∃ (L : Mat (completedGroupAlgebra G k) b (b * H.index))
      (N : Mat (completedGroupAlgebra H k) (b * H.index) (b * H.index * H.index))
      (J : Mat (completedGroupAlgebra H k) (b * H.index * H.index) (b * H.index))
      (I : Mat (completedGroupAlgebra H k) (b * H.index) b),
      IsCosetRestriction H e L N ∧ M * I = 1 ∧ M * N = 0 ∧ N * J = 1 - I * M := by
  let I := (1 : Mat (completedGroupAlgebra H k) (b * H.index) (b * H.index)).submatrix
    id (fun l : Fin b => finProdFinEquiv (l, j))
  have hm : M * I = 1 := by
    change (M * (1 : Mat (completedGroupAlgebra H k) (b * H.index) (b * H.index))).submatrix
      id (fun l : Fin b => finProdFinEquiv (l, j)) = 1
    rw [Matrix.mul_one]
    exact cosetColumn_identity H j P M hi hp
  obtain ⟨L, N, hn, hl⟩ := exists_cosetMatrix_of_column H ho e ch j (1 - I * M)
  let J := (1 : Mat (completedGroupAlgebra H k) (b * H.index * H.index)
    (b * H.index * H.index)).submatrix id
      (fun l : Fin (b * H.index) => finProdFinEquiv (l, j))
  refine ⟨L, N, J, I, hn, hm, ?_, ?_⟩
  · have hh := ht.mul H e hn
    have hz : (P * M * N).submatrix id
        (fun l : Fin (b * H.index) => finProdFinEquiv (l, j)) = 0 := by
      change P * M * N.submatrix id (fun l => finProdFinEquiv (l, j)) = 0
      rw [← hl, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc M, hm,
        Matrix.one_mul, sub_self, Matrix.mul_zero]
    have he := hh.zero_of_column H ho e ch j hz
    apply hi _
    dsimp only
    rw [← Matrix.mul_assoc, he, Matrix.mul_zero]
  · change (N * (1 : Mat (completedGroupAlgebra H k) (b * H.index * H.index)
      (b * H.index * H.index))).submatrix id (fun l => finProdFinEquiv (l, j)) = _
    rw [Matrix.mul_one, ← hl]

end B0188
