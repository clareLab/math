import B0008.Statements.Rank
import B0008.Common

namespace B0008

open B0008.Statements
open OAI.LinearAlgebra.SpectralBooks Matrix
open scoped NNReal

noncomputable section

theorem one_le_rank_of_ne {F : Type} [Field F] {A : Matrix (Fin 2) (Fin 2) F} (hA : A ≠ 0) :
    1 ≤ A.rank := by
  obtain ⟨i, j, h⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hA (Matrix.ext fun i j => by simp [hc i j])
  have h1 : (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).rank = 1 := by
    rw [rank_of_det_ne_zero (by simpa [det_fin_one] using h)]
    simp
  rw [← h1]
  exact rank_submatrix_le _ _ _

theorem rank_two_of_det {F : Type} [Field F] {A : Matrix (Fin 2) (Fin 2) F} {n : ℕ}
    (h : A.det ≠ 0) (hn : n = 2) : A.rank = n := by
  rw [rank_of_det_ne_zero h, Fintype.card_fin, hn]

theorem rank_one_of_det {F : Type} [Field F] {A : Matrix (Fin 2) (Fin 2) F} {n : ℕ}
    (hA : A ≠ 0) (h : A.det = 0) (hn : n = 1) : A.rank = n := by
  have hB : adjugate A ≠ 0 := by
    intro hB
    apply hA
    have := adjugate_adjugate A (by simp)
    rw [hB, adjugate_zero, Fintype.card_fin] at this
    simpa using this.symm
  have hAB : A * adjugate A = 0 := by rw [mul_adjugate, h, zero_smul]
  have hle := rank_add_rank_le_card_of_mul_eq_zero hAB
  have h1 := one_le_rank_of_ne hA
  have h2 := one_le_rank_of_ne hB
  rw [Fintype.card_fin] at hle
  omega

theorem rank_zero_of_eq {F : Type} [Field F] {A : Matrix (Fin 2) (Fin 2) F} {n : ℕ}
    (h : A = 0) (hn : n = 0) : A.rank = n := by
  rw [h, rank_zero, hn]

def rankTable : Fin 5 → Fin 5 → ℕ :=
  ![![0, 2, 1, 1, 1], ![2, 0, 1, 1, 1], ![1, 1, 0, 2, 1], ![1, 1, 2, 0, 2], ![1, 1, 1, 2, 0]]

theorem rank_table (i j : Fin 5) : (binaryFive i - binaryFive j).rank = rankTable i j := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact rank_zero_of_eq (by decide) (by decide)
    | exact rank_two_of_det (by rw [det_fin_two]; decide) (by decide)
    | exact rank_one_of_det (by decide) (by rw [det_fin_two]; decide) (by decide)

def rankSide : ℝ := Real.sqrt 2 / 2

theorem rankSide_sq : rankSide ^ 2 = 1 / 2 := by
  rw [rankSide, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def rankPage : Fin 5 → Fin 3 := ![0, 0, 1, 0, 2]

def rankHeight : Fin 5 → ℝ := ![0, 0, 1 / 2, 1 / 2, 1 / 2]

def rankX : Fin 5 → ℝ := ![-rankSide, rankSide, 0, 0, 0]

def rankY : Fin 5 → ℝ := ![0, 0, -1 / 2, 1 / 2, -1 / 2]

def rankPoint (i : Fin 5) : Book (EuclideanSpace ℝ (Fin 2)) :=
  bookPoint (rankPage i) (rankHeight i).toNNReal !₂[rankX i, rankY i]

theorem rankHeight_nonneg (i : Fin 5) : 0 ≤ rankHeight i := by
  fin_cases i <;> norm_num [rankHeight]

def rankSq (i j : Fin 5) : ℝ :=
  (if rankPage i = rankPage j then |rankHeight i - rankHeight j|
    else rankHeight i + rankHeight j) ^ 2 +
    ((rankX i - rankX j) ^ 2 + (rankY i - rankY j) ^ 2)

theorem dist_rankPoint (i j : Fin 5) :
    dist (rankPoint i) (rankPoint j) = Real.sqrt (rankSq i j) := by
  rw [rankPoint, rankPoint, book_dist, EuclideanSpace.dist_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two,
    Real.coe_toNNReal _ (rankHeight_nonneg i), Real.coe_toNNReal _ (rankHeight_nonneg j), rankSq]
  simp [Real.dist_eq, sq_abs]

theorem rankSq_eq (i j : Fin 5) : rankSq i j = rankTable i j := by
  have hc := rankSide_sq
  fin_cases i <;> fin_cases j <;>
    norm_num [rankSq, rankPage, rankHeight, rankX, rankY, rankTable] <;> linarith

theorem rankFivePoint : RankFivePoint := by
  intro K _ h hCN
  obtain ⟨P⟩ := bookPrices_of_hyp (n := 2) h hCN
  refine realizable_of_points P rankPoint fun i j => ?_
  rw [dist_rankPoint, rankSq_eq, rankFive, rank_table]

end

end B0008
