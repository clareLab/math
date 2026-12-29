module

public import B0183.ProP.OvergroupApproximation

public section

namespace B0188

open B0176 B0183

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type*} [CommRing R] [IsDomain R] {a c : ℕ}

theorem positive_rank_refinement (W : OpenNormalSubgroup G)
    (A : Mat (LocalizedGroupAlgebra G R) a c) (ha : A ≠ 0) :
    ∃ U ≤ W, 0 < normalizedRank A U := by
  classical
  obtain ⟨s, hs, M, hm⟩ := exists_smul_matrix_eq A
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact ha (Matrix.ext h)
  have hn : M i j ≠ 0 := by
    intro hz
    have hc : algebraMap R (FractionRing R) s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs)
    have h := congrFun (congrFun hm i) j
    rw [Matrix.smul_apply, ← algebraMap_smul (FractionRing R) s, Matrix.map_apply,
      hz, map_zero] at h
    exact smul_ne_zero hc hij h
  obtain ⟨V, hv⟩ : ∃ V, (M i j).val V ≠ 0 := by
    by_contra! h
    exact hn (Subtype.ext (funext h))
  let U := V ⊓ W
  have hu : (M i j).val U ≠ 0 := by
    intro h
    apply hv
    rw [← (M i j).property U V inf_le_left, h, map_zero]
  obtain ⟨x, hx⟩ : ∃ x, ((M i j).val U).coeff x ≠ 0 := by
    by_contra! h
    apply hu
    ext x
    exact h x
  let _ := Fintype.ofFinite (GroupQuotient U)
  let N := quotientMatrix (M.map (toLocalization G R)) U
  let I := fun _ : Fin 1 => (i, x)
  let J := fun _ : Fin 1 => (j, (1 : GroupQuotient U))
  have hd : (N.submatrix I J).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    change (fractionEvaluation R U (toLocalization G R (M i j))).coeff (x * 1⁻¹) ≠ 0
    rw [inv_one, mul_one, fractionEvaluation_toLocalization, MonoidAlgebra.coeff_mapRingHom]
    intro hz
    exact hx (IsFractionRing.injective R (FractionRing R) (hz.trans (map_zero _).symm))
  have hr := N.rank_submatrix_le I J
  rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hr
  have hi : 0 < U.toSubgroup.index := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  refine ⟨U, inf_le_right, ?_⟩
  rw [← normalizedRank_smul hs, hm]
  exact div_pos (Nat.cast_pos.mpr (show 0 < N.rank from hr)) (Nat.cast_pos.mpr hi)

end B0188
