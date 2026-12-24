module

public import B0102.Blowup.Main

@[expose] public section

open Finset

namespace B0102.Blowup

open B0035.Statements

theorem costOT_eq {V : Type*} [Fintype V] (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (Q : Matrix V V ℝ) :
    costOT G H Q = ∑ i, ∑ u, ∑ j, ∑ v, Q i u * Q j v * |G.adjMatrix ℝ i j - H.adjMatrix ℝ u v| := by
  unfold costOT
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun j _ => sum_congr rfl fun v _ => by ring

theorem coupling_sums {Q : Matrix (Fin 4) (Fin 4) ℝ} (hQ : IsCoupling Q) :
    (∀ i, ∑ u, Q i u = 1 / 4) ∧ ∀ u, ∑ i, Q i u = 1 / 4 := by
  obtain ⟨-, hr, hc⟩ := hQ
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hr hc
  exact ⟨hr, hc⟩

theorem costOT_lower (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQ : IsCoupling Q) :
    5 / 16 ≤ costOT triangleWithIsolatedVertex twoDisjointEdges Q := by
  obtain ⟨hr, hc⟩ := coupling_sums hQ
  rw [costOT_eq, quad_abs _ _ Q (1 / 4) (1 / 4) hr hc, sum_adj_triangle, sum_adj_edges]
  have := commonPairs_bound Q (1 / 4) hQ.1 hr hc
  linarith

noncomputable def optimalCoupling : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 4, 0, 0, 0; 0, 1 / 8, 1 / 8, 0; 0, 1 / 8, 0, 1 / 8; 0, 0, 1 / 8, 1 / 8]

theorem isCoupling_optimalCoupling : IsCoupling optimalCoupling := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [optimalCoupling]
  · simp only [Fintype.card_fin, Nat.cast_ofNat]
    fin_cases i <;> simp [optimalCoupling, Fin.sum_univ_four] <;> norm_num
  · simp only [Fintype.card_fin, Nat.cast_ofNat]
    fin_cases j <;> simp [optimalCoupling, Fin.sum_univ_four] <;> norm_num

theorem costOT_optimalCoupling :
    costOT triangleWithIsolatedVertex twoDisjointEdges optimalCoupling = 5 / 16 := by
  obtain ⟨hr, hc⟩ := coupling_sums isCoupling_optimalCoupling
  rw [costOT_eq, quad_abs _ _ _ (1 / 4) (1 / 4) hr hc, sum_adj_triangle, sum_adj_edges]
  have h := commonPairs_eq optimalCoupling
  norm_num [optimalCoupling] at h
  change commonPairs triangleWithIsolatedVertex twoDisjointEdges optimalCoupling = 5 / 32 at h
  linarith

theorem deltaOT_triangle : deltaOT triangleWithIsolatedVertex twoDisjointEdges = 5 / 16 := by
  unfold deltaOT
  have : Nonempty {Q : Matrix (Fin 4) (Fin 4) ℝ // IsCoupling Q} :=
    ⟨⟨optimalCoupling, isCoupling_optimalCoupling⟩⟩
  refine le_antisymm ?_ (le_ciInf fun Q => costOT_lower Q.1 Q.2)
  have h := ciInf_le (f := fun Q : {Q : Matrix (Fin 4) (Fin 4) ℝ // IsCoupling Q} =>
      costOT triangleWithIsolatedVertex twoDisjointEdges Q.1)
    ⟨5 / 16, by rintro _ ⟨Q, rfl⟩; exact costOT_lower Q.1 Q.2⟩
    ⟨optimalCoupling, isCoupling_optimalCoupling⟩
  dsimp only at h
  rw [costOT_optimalCoupling] at h
  exact h

theorem deltaEd_blowup_one {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    deltaEd (blowup G 1) (blowup H 1) = deltaEd G H := by
  unfold deltaEd
  have hcard : Fintype.card (V × Fin 1) = Fintype.card V := by simp
  rw [hcard]
  congr 1
  refine Equiv.iInf_congr (Equiv.permCongr (Equiv.prodUnique V (Fin 1))) fun σ => ?_
  unfold costPerm
  rw [← (Equiv.prodUnique V (Fin 1)).symm.sum_comp]
  refine sum_congr rfl fun v _ => ?_
  rw [← (Equiv.prodUnique V (Fin 1)).symm.sum_comp]
  refine sum_congr rfl fun v' _ => ?_
  rw [adjMatrix_blowup, adjMatrix_blowup]
  rfl

theorem deltaEd_triangle : deltaEd triangleWithIsolatedVertex twoDisjointEdges = 3 / 8 := by
  rw [← deltaEd_blowup_one, (edit_distance_of_blowups 1 le_rfl).2]
  norm_num [eta]

theorem blowups_and_optimal_transport :
    (∀ b : ℕ, 1 ≤ b →
      deltaEd (blowup triangleWithIsolatedVertex b) (blowup twoDisjointEdges b) =
        5 / 16 + eta b ^ 2 / 16) ∧
      deltaOT triangleWithIsolatedVertex twoDisjointEdges = 5 / 16 ∧
      ∃ Q : Matrix (Fin 4) (Fin 4) ℝ,
        IsCoupling Q ∧ costOT triangleWithIsolatedVertex twoDisjointEdges Q = 5 / 16 :=
  ⟨fun b hb => (edit_distance_of_blowups b hb).2, deltaOT_triangle, optimalCoupling,
    isCoupling_optimalCoupling, costOT_optimalCoupling⟩

end B0102.Blowup
