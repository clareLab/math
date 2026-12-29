module

public import B0183.ProP.Approximation
public import B0183.ProP.MagnusSurjective
public import B0183.ProP.RegularRepresentation
public import B0176.Rank.InnerRank
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w

section Regular

variable {K : Type u} [CommRing K] {C : Type v} [Group C] {a b c : ℕ}

def regularMatrix (M : Matrix (Fin a) (Fin b) (MonoidAlgebra K C)) :
    Matrix (Fin a × C) (Fin b × C) K :=
  Matrix.of fun i j => (M i.1 j.1).coeff (i.2 * j.2⁻¹)

theorem regularMatrix_mul [Fintype C] (M : Matrix (Fin a) (Fin b) (MonoidAlgebra K C))
    (N : Matrix (Fin b) (Fin c) (MonoidAlgebra K C)) :
    regularMatrix (M * N) = regularMatrix M * regularMatrix N := by
  ext ⟨i, g⟩ ⟨k, h⟩
  simp only [regularMatrix, Matrix.of_apply, Matrix.mul_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ (fun _ => mul_zero _)]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun y => by simp [mul_assoc])

end Regular

theorem rank_regularMatrix_le {K : Type u} [Field K] {C : Type v} [Group C] [Fintype C]
    {a b r : ℕ} {M : Matrix (Fin a) (Fin b) (MonoidAlgebra K C)}
    (P : Matrix (Fin a) (Fin r) (MonoidAlgebra K C))
    (Q : Matrix (Fin r) (Fin b) (MonoidAlgebra K C))
    (h : M = P * Q) : (regularMatrix M).rank ≤ r * Fintype.card C := by
  rw [h, regularMatrix_mul]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  rw [Fintype.card_prod, Fintype.card_fin]

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  {R : Type u} [CommRing R] [IsDomain R] (I : Ideal R) [IsAdicComplete I R] (hp : (p : R) ∈ I)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

theorem quotientSeriesEval_eq_partialSum (hpR : (p : R) = 0) (U : OpenNormalSubgroup G)
    (f : Series R X) {N : ℕ} (hN : Nat.card (GroupQuotient U) ≤ N) :
    quotientSeriesEval I hp hG b U f = (quotientFamily I hp hG b U).partialSum N f := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hpR
  set y := quotientFamily I hp hG b U
  have hterm : ∀ n, Nat.card (GroupQuotient U) ≤ n → y.term n f = 0 := by
    intro n hn
    refine Finset.sum_eq_zero fun w hw => ?_
    have hw' : (w.map y.elem).prod = 0 := by
      have h0 := prod_single_sub_one_eq_zero (k := R) p (Nat.card (GroupQuotient U))
        (GroupQuotient U) rfl (hG.isPGroup_quotient U)
        (w.map fun x => (QuotientGroup.mk (b.generators x) : GroupQuotient U))
        (by rw [List.length_map, (Series.mem_words.mp hw).1]; exact hn)
      rw [List.map_map] at h0
      exact h0
    rw [hw', smul_zero]
  have hsum : ∀ N', N ≤ N' → y.partialSum N' f = y.partialSum N f := by
    intro N' hN'
    unfold Series.NilpotentFamily.partialSum
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hN') fun n hn hn' => ?_).symm
    exact hterm n (hN.trans (not_lt.mp fun h => hn' (Finset.mem_range.mpr h)))
  refine (y.eq_evalFun fun h => ⟨max (y.bound h) N, le_max_left _ _, ?_⟩).symm
  rw [hsum _ (le_max_right _ _), sub_self]
  exact zero_mem _

omit [Fact p.Prime] [IsDomain R] in
theorem natCast_mem_bot_of_eq_zero (hpR : (p : R) = 0) :
    (p : FractionRing R) ∈ (⊥ : Ideal (FractionRing R)) := by
  rw [Ideal.mem_bot, ← map_natCast (algebraMap R (FractionRing R)), hpR, map_zero]

theorem mapRingHom_quotientSeriesEval (hpR : (p : R) = 0) (U : OpenNormalSubgroup G)
    (f : Series R X) :
    MonoidAlgebra.mapRingHom _ (algebraMap R (FractionRing R)) (quotientSeriesEval I hp hG b U f) =
      quotientSeriesEval ⊥ (natCast_mem_bot_of_eq_zero hpR) hG b U
        (Series.map (algebraMap R (FractionRing R)) f) := by
  have hpK : (p : FractionRing R) = 0 := Ideal.mem_bot.mp (natCast_mem_bot_of_eq_zero hpR)
  rw [quotientSeriesEval_eq_partialSum I hp hG b hpR U f le_rfl,
    quotientSeriesEval_eq_partialSum ⊥ (natCast_mem_bot_of_eq_zero hpR) hG b hpK U _ le_rfl]
  simp only [Series.NilpotentFamily.partialSum, Series.NilpotentFamily.term, map_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_list_prod, List.map_map]
  congr 1
  · simp [MonoidAlgebra.coe_algebraMap, Series.coeff_map]
  · congr 1
    refine List.map_congr_left fun x _ => ?_
    simp [quotientFamily, groupFamily, map_sub, map_one]

theorem normalizedRank_le_of_charP (hpR : (p : R) = 0) {a c : ℕ} (F : Mat (Series R X) a c)
    (U : OpenNormalSubgroup G) :
    normalizedRank ((F.map (basisEvaluation I hp hG b)).map (toLocalization G R)) U ≤
      innerRank (F.map (Series.mapRingHom (algebraMap R (FractionRing R)))) := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  set F' := F.map (Series.mapRingHom (algebraMap R (FractionRing R)))
  have hne : {r : ℕ | ∃ (P : Mat (Series (FractionRing R) X) a r)
      (Q : Mat (Series (FractionRing R) X) r c), F' = P * Q}.Nonempty :=
    ⟨c, F', 1, (Matrix.mul_one F').symm⟩
  obtain ⟨P, Q, hPQ⟩ := Nat.sInf_mem hne
  let Φ := quotientSeriesEval ⊥ (natCast_mem_bot_of_eq_zero hpR) hG b U
  have hM : ((F.map (basisEvaluation I hp hG b)).map (toLocalization G R)).map
      (fractionEvaluation R U) = P.map Φ * Q.map Φ := by
    rw [← Matrix.map_mul, ← hPQ]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, F']
    rw [fractionEvaluation_toLocalization]
    show MonoidAlgebra.mapRingHom _ _ (quotientSeriesEval I hp hG b U (F i j)) = _
    rw [mapRingHom_quotientSeriesEval I hp hG b hpR U]
    rfl
  have hc : Fintype.card (GroupQuotient U) = U.toSubgroup.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hi : (0 : ℝ) < U.toSubgroup.index := by
    rw [← hc]
    exact_mod_cast Fintype.card_pos
  have hrank : quotientRank ((F.map (basisEvaluation I hp hG b)).map (toLocalization G R)) U ≤
      innerRank F' * U.toSubgroup.index := by
    change (regularMatrix (((F.map (basisEvaluation I hp hG b)).map (toLocalization G R)).map
      (fractionEvaluation R U))).rank ≤ _
    rw [← hc]
    exact rank_regularMatrix_le _ _ hM
  unfold normalizedRank
  rw [div_le_iff₀ hi]
  exact_mod_cast hrank

omit [IsDomain R] in
theorem exists_series_matrix {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ F : Mat (Series R X) a c, F.map (basisEvaluation I hp hG b) = A := by
  choose f hf using basisEvaluation_surjective I hp hG b
  exact ⟨A.map f, Matrix.ext fun i j => hf (A i j)⟩

theorem quotientRankBound_of_charP (hpR : (p : R) = 0) {a c : ℕ}
    (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ F : Mat (Series R X) a c, F.map (basisEvaluation I hp hG b) = A ∧
      QuotientRankBound (A.map (toLocalization G R))
        (innerRank (F.map (Series.mapRingHom (algebraMap R (FractionRing R))))) := by
  obtain ⟨F, hF⟩ := exists_series_matrix I hp hG b A
  refine ⟨F, hF, fun U => ?_⟩
  rw [← hF]
  exact normalizedRank_le_of_charP I hp hG b hpR F U

end B0183
