module

public import B0183.ProP.RankMonotonicity
public import B0183.ProP.MixedCharacteristicBound

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w z

variable {R : Type u} [CommRing R] [IsDomain R] {k : Type w} [Field k]

omit [IsDomain R] in
theorem rank_map_le_of_injective {K : Type z} [Field K] (φ : R →+* k) (ι : R →+* K)
    (hι : Function.Injective ι) {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n R) :
    (M.map φ).rank ≤ (M.map ι).rank := by
  by_contra! h
  obtain ⟨r, c, hd⟩ := exists_det_submatrix_ne_zero (M.map φ) le_rfl
  obtain ⟨P, Q, hPQ⟩ := exists_eq_mul_of_rank (M.map ι)
  have he := det_submatrix_mul_eq_zero P Q (by rw [Fintype.card_fin]; exact h) r c
  rw [← hPQ, ← RingHom.map_det_submatrix, ← map_zero ι] at he
  exact hd (by rw [← RingHom.map_det_submatrix, hι he, map_zero])

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a b : ℕ}

def specializedMatrix (φ : R →+* k) (A : Mat (completedGroupAlgebra G R) a b)
    (U : OpenNormalSubgroup G) : Mat (MonoidAlgebra k (GroupQuotient U)) a b :=
  (A.map (quotientEvaluation R U)).map (mapRingHom _ φ)

theorem specialized_rank_le (φ : R →+* k) (A : Mat (completedGroupAlgebra G R) a b)
    (U : OpenNormalSubgroup G) :
    let _ := Fintype.ofFinite (GroupQuotient U)
    (regularMatrix (specializedMatrix φ A U)).rank ≤
      quotientRank (A.map (toLocalization G R)) U := by
  let _ := Fintype.ofFinite (GroupQuotient U)
  let M := regularMatrix (A.map (quotientEvaluation R U))
  have he : quotientMatrix (A.map (toLocalization G R)) U = M.map (algebraMap R (FractionRing R)) :=
    by
      ext i j
      simp only [quotientMatrix, M, regularMatrix, Matrix.of_apply, Matrix.map_apply,
        fractionEvaluation_toLocalization, coeff_mapRingHom]
      rfl
  change _ ≤ (quotientMatrix _ U).rank
  rw [he, specializedMatrix, regularMatrix_map]
  exact rank_map_le_of_injective φ _ (IsFractionRing.injective R (FractionRing R)) M

variable [T2Space G] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem normalizedRank_specialization_le (hG : IsProPGroup p G) (φ : R →+* k)
    (A : Mat (completedGroupAlgebra G R) a b) {U V : OpenNormalSubgroup G}
    [Fintype (GroupQuotient V)] (h : U ≤ V) :
    ((regularMatrix (specializedMatrix φ A V)).rank : ℝ) / V.toSubgroup.index ≤
      normalizedRank (A.map (toLocalization G R)) U := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  have he : (specializedMatrix φ A U).map (mapDomainAlgHom k k (quotientHom h)) =
      specializedMatrix φ A V := by
    refine Matrix.ext fun i j => ?_
    exact (quotientAlgebraMap_mapRingHom φ h (quotientEvaluation R U (A i j))).trans
      (congrArg (mapRingHom _ φ) (quotientEvaluation_compatible R h (A i j)))
  have hr := card_mul_rank_mapDomain_le (quotientHom h) p (hG.isPGroup_quotient U)
    (specializedMatrix φ A U)
  rw [he, mul_comm (Fintype.card (GroupQuotient U))] at hr
  have hc : ∀ (W : OpenNormalSubgroup G) [Fintype (GroupQuotient W)],
      W.toSubgroup.index = Fintype.card (GroupQuotient W) := by
    intro W _
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  unfold normalizedRank
  rw [hc V, hc U, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast Fintype.card_pos)]
  exact_mod_cast hr.trans (Nat.mul_le_mul_right _ (specialized_rank_le φ A U))

theorem quotientRankSpecialization : Statements.QuotientRankSpecialization := by
  intro p _ R _ _ k _ _ φ G _ _ _ _ _ hG a b A U V h
  let _ := Fintype.ofFinite (GroupQuotient V)
  have hr := normalizedRank_specialization_le hG φ A h
  rw [specializedMatrix, regularMatrix_map] at hr
  exact hr

end B0183
