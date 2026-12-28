module

public import B0173.Classification.Bounds
public import B0173.Classification.BipartiteLowerBound
public import B0173.Classification.NonRedundancy

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder Kronecker

noncomputable section

theorem linearNonRedundancyQuadraticSparsification :
    Statements.LinearNonRedundancyQuadraticSparsification := by
  intro P hP hr n hn ε hε hε'
  have hd : ∀ t : Fin 2, (![1, 2] : Fin 2 → ℂ) t ≠ 0 := by
    intro t
    fin_cases t <;> simp
  refine ⟨nonRedundancyNumber_kronecker_diagonal hP hr hd hn, ?_⟩
  obtain ⟨p, q, μ, hμ, hp, hq, hPp, hPq⟩ := exists_unit_vectors_of_rank_eq_one hP hr
  have hB : (diagonal (![1, 2] : Fin 2 → ℂ)).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro t
    fin_cases t <;> norm_num
  refine le_sparsificationNumber (hP.kronecker hB) hε.le (completeBipartiteWeight_nonneg n)
    fun w' hw' => ?_
  rw [Nat.ceil_le]
  have h := le_supportCount_of_isSparsifier_bipartite (u := Pi.single 0 1) (v := Pi.single 1 1)
    (α := 1) (β := 2) hμ zero_le_one two_pos hε.le (by nlinarith) hp hq
    (by simp [dotProduct, Fin.sum_univ_two]) (by simp [dotProduct, Fin.sum_univ_two])
    (dotProduct_mulVec_of_eq_smul hp hPp) (by rw [hPq, dotProduct_zero])
    (by simp [dotProduct, mulVec, Fin.sum_univ_two, diagonal])
    (by simp [dotProduct, mulVec, Fin.sum_univ_two, diagonal]) hw'
  have e : ((1 - ε) * 2 ^ 2 - (1 + ε) * 1 ^ 2) /
      ((1 - ε) * 2 ^ 2 - (1 + ε) * 1 ^ 2 + 2 * ε * 1 * 2) = (3 - 5 * ε) / (3 - ε) := by
    congr 1 <;> ring
  rw [e] at h
  exact h.1

end

end B0173
