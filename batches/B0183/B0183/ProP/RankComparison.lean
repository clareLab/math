module

public import B0183.ProP.Denominators
public import B0183.ProP.RegularRepresentation
public import B0176.Rank.InnerRank

@[expose] public section

open B0176

noncomputable section

namespace B0183

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R] {a c r : ℕ}

theorem normalizedRank_mul_le (P : Mat (LocalizedGroupAlgebra G R) r a)
    (A : Mat (LocalizedGroupAlgebra G R) a c) (Q : Mat (LocalizedGroupAlgebra G R) c r)
    (U : OpenNormalSubgroup G) :
    normalizedRank (P * A * Q) U ≤ normalizedRank A U := by
  classical
  let _ := finite_groupQuotient U
  let _ := Fintype.ofFinite (GroupQuotient U)
  unfold normalizedRank
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  change (quotientMatrix _ U).rank ≤ (quotientMatrix _ U).rank
  rw [quotientMatrix_mul, quotientMatrix_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem innerRank_le_of_smul_eq_map {S : Type w} [Ring S] (e : S →+* LocalizedGroupAlgebra G R)
    {A : Mat (LocalizedGroupAlgebra G R) a c} {d : R} (hd : d ≠ 0) {F : Mat S a c}
    (h : d • A = F.map e) : innerRank A ≤ innerRank F := by
  have hn : algebraMap R (FractionRing R) d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hd)
  have he : (algebraMap R (FractionRing R) d)⁻¹ • (F.map e) = A := by
    rw [← h, ← algebraMap_smul (FractionRing R) d A, inv_smul_smul₀ hn]
  obtain ⟨P, Q, hPQ⟩ := Nat.sInf_mem
    (show {n : ℕ | ∃ (P : Mat S a n) (Q : Mat S n c), F = P * Q}.Nonempty from
      ⟨c, F, 1, (Matrix.mul_one F).symm⟩)
  refine innerRank_le_of_eq_mul ((algebraMap R (FractionRing R) d)⁻¹ • P.map e) (Q.map e) ?_
  have hm : A = (algebraMap R (FractionRing R) d)⁻¹ • (P.map e * Q.map e) := by
    rw [← Matrix.map_mul, ← hPQ, he]
  exact hm.trans (Matrix.smul_mul _ (P.map e) (Q.map e)).symm

end B0183
