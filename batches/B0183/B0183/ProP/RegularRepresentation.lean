module

public import B0183.Statements.Auxiliary

@[expose] public section

open B0176

noncomputable section

namespace B0183

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] {R : Type v} [CommRing R] {a b c : ℕ}

theorem quotientMatrix_mul (A : Matrix (Fin a) (Fin b) (LocalizedGroupAlgebra G R))
    (B : Matrix (Fin b) (Fin c) (LocalizedGroupAlgebra G R)) (U : OpenNormalSubgroup G)
    [Fintype (GroupQuotient U)] :
    quotientMatrix (A * B) U = quotientMatrix A U * quotientMatrix B U := by
  ext ⟨i, g⟩ ⟨k, h⟩
  simp only [quotientMatrix, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ (fun _ => mul_zero _)]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun y => by simp [mul_assoc])

variable [IsTopologicalGroup G] [CompactSpace G] [IsDomain R]

theorem normalizedRank_le_of_eq_mul {r : ℕ}
    {A : Matrix (Fin a) (Fin b) (LocalizedGroupAlgebra G R)}
    (P : Matrix (Fin a) (Fin r) (LocalizedGroupAlgebra G R))
    (Q : Matrix (Fin r) (Fin b) (LocalizedGroupAlgebra G R)) (h : A = P * Q)
    (U : OpenNormalSubgroup G) : normalizedRank A U ≤ r := by
  classical
  let _ := finite_groupQuotient U
  let _ := Fintype.ofFinite (GroupQuotient U)
  have hc : Fintype.card (GroupQuotient U) = U.toSubgroup.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hi : (0 : ℝ) < U.toSubgroup.index := by
    rw [← hc]
    exact_mod_cast Fintype.card_pos
  have hrank : quotientRank A U ≤ r * U.toSubgroup.index := by
    change (quotientMatrix A U).rank ≤ _
    rw [h, quotientMatrix_mul]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
    rw [Fintype.card_prod, Fintype.card_fin, hc]
  unfold normalizedRank
  rw [div_le_iff₀ hi]
  exact_mod_cast hrank

theorem normalizedRank_le_innerRank (A : Mat (LocalizedGroupAlgebra G R) a b)
    (U : OpenNormalSubgroup G) : normalizedRank A U ≤ innerRank A := by
  have hne : {r : ℕ | ∃ (P : Mat (LocalizedGroupAlgebra G R) a r)
      (Q : Mat (LocalizedGroupAlgebra G R) r b), A = P * Q}.Nonempty :=
    ⟨b, A, 1, (Matrix.mul_one A).symm⟩
  obtain ⟨P, Q, hPQ⟩ := Nat.sInf_mem hne
  exact normalizedRank_le_of_eq_mul P Q hPQ U

end B0183
