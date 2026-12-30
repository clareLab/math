module

public import B0194.Rank.TriangularBlocks

@[expose] public noncomputable section

namespace B0194.TriangularSystem

open PP Matrix

universe u

variable {R : Type u} [Ring R] (D : TriangularSystem R)
  {κ μ ν α : Type} [Fintype κ] [Fintype μ] [Fintype ν] [Fintype α]

variable (A : Matrix μ κ R)

theorem length_nullSpace (ρ : SylvesterRank R) :
    length ρ (nullSpace A) = Fintype.card κ - ρ.rankOf A := length_kernel ρ A

def diagonalValue : ℝ :=
  (∑ e, (D.edgeRank e).rankOf (A.map (D.edge e))) +
    ∑ v, (D.vertexRank v).rankOf (A.map (D.vertex v))

theorem diagonalValue_le : D.diagonalValue A ≤ D.value A := by
  apply D.le_value
  intro b
  apply add_le_add <;> apply Finset.sum_le_sum
  · intro e _
    have h := length_mono (D.edgeRank e) (b.input_pp e)
      (definable_nullSpace (D.edgeRank e) _) (b.kill e)
    rw [length_nullSpace] at h
    linarith
  · intro v _
    rw [← rank_ofMatrix]
    apply length_mono _ (split_image (D.vertexRank v)
      (admissible_linearRelation (D.vertexRank v) _).pp).1 (b.output_pp v)
    rintro M y ⟨x, hx⟩
    exact (show act (A.map (D.vertex v)) x = y from hx) ▸ b.range v M x


def diagonalBound (h : ∀ i, A.map (D.arrow i) = 0) : D.Bound A where
  input e := nullSpace (A.map (D.edge e))
  output v := image (linearRelation (A.map (D.vertex v)))
  input_pp e := definable_nullSpace (D.edgeRank e) _
  output_pp v := (split_image (D.vertexRank v)
    (admissible_linearRelation (D.vertexRank v) _).pp).1
  kill _ := le_rfl
  range _ _ x := ⟨x, rfl⟩
  maps := by
    intro i M x _
    rw [h, zero_act]
    exact ⟨0, act_zero _⟩

theorem value_of_diagonal (h : ∀ i, A.map (D.arrow i) = 0) :
    D.value A = D.diagonalValue A := by
  refine le_antisymm ((D.value_le _ (D.diagonalBound A h)).trans_eq ?_) (D.diagonalValue_le A)
  unfold Bound.cost diagonalValue
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    simp only [diagonalBound, length_nullSpace, sub_sub_cancel]
  · exact Finset.sum_congr rfl fun v _ => rank_ofMatrix (D.vertexRank v) _

theorem value_zero : D.value (0 : Matrix μ κ R) = 0 := by
  rw [D.value_of_diagonal _ (fun i => Matrix.map_zero _ (map_zero _))]
  simp [diagonalValue, SylvesterRank.rankOf, SylvesterRank.rank_zero]

theorem value_one : D.value (1 : Mat R 1 1) = D.normalization := by
  have ha (i : D.I) : (1 : Mat R 1 1).map (D.arrow i) = 0 := by
    ext j k
    simp [Subsingleton.elim j k, D.arrow_one]
  rw [D.value_of_diagonal _ ha]
  simp [diagonalValue, Matrix.map_one _ (map_zero _) (map_one _),
    SylvesterRank.rankOf_one, normalization]

def rank (hpos : 0 < D.normalization) : SylvesterRank R where
  rank A := D.value A / D.normalization
  rank_nonneg A := div_nonneg (D.value_nonneg A) hpos.le
  rank_zero := by intros; rw [value_zero, zero_div]
  rank_one := by rw [D.value_one, div_self hpos.ne']
  rank_mul_le_left A B := div_le_div_of_nonneg_right (D.value_mul_le_left A B) hpos.le
  rank_mul_le_right A B := div_le_div_of_nonneg_right (D.value_mul_le_right A B) hpos.le
  rank_directSum := by
    intro m n s t A B
    rw [directSum, D.value_reindex, D.value_diagonal, add_div]
  le_rank_upperTriangular := by
    intro m n s t A C B
    rw [upperTriangular, D.value_reindex, ← add_div]
    exact div_le_div_of_nonneg_right (D.le_value_triangular A C B) hpos.le

end B0194.TriangularSystem
