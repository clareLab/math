module

public import B0183.Series.RankApproximation
public import B0183.ProP.FieldMatrixApproximation

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open Filter IsLocalRing Series

universe u v w

theorem finiteDimensionalApproximation : Statements.FiniteDimensionalApproximation := by
  intro k _ X _ a c A ε hε
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨R, hr⟩ := FiniteAction.exists_ratio_gt A
    ((sub_lt_self _ hε).trans_le (FiniteAction.innerRank_le_supRank A))
  exact ⟨R.dim, R.length, R.matrix, R.dim_pos, R.matrix_C, R.matrix_vanish,
    ((lt_div_iff₀ R.dim_pos_real).mp hr).trans_le (Nat.cast_le.mpr (R.rank_le_matrix A))⟩

theorem fieldMatrixApproximation : FieldMatrixApproximation := by
  intro k _ X _ n _ F hr ε hε
  have h := FiniteAction.exists_rank_approximation F ε hε
  rwa [hr] at h

theorem principalRankLimit : PrincipalRankLimit.{u, v, w} :=
  principalRankLimit_of_finiteMatrixApproximation
    (finiteMatrixApproximation_of_field fieldMatrixApproximation)

theorem principalQuotientLimit : PrincipalQuotientLimit.{u, v, w} :=
  principalQuotientLimit_of_approximation
    (finiteMatrixApproximation_of_field fieldMatrixApproximation)

theorem freeRankLimit : Statements.FreeRankLimit.{u, v, w} :=
  freeRankLimit_of_principalRankLimit principalRankLimit

theorem principalFreeApproximation : Statements.PrincipalFreeApproximation := by
  intro p _ R _ _ _ _ _ _ G _ _ _ _ _ hG X b a c
  have hp := natCast_mem_maximalIdeal p (R := R)
  let e := basisEvaluation (maximalIdeal R) hp hG b
  let φ := toLocalization G R
  have h (A : Mat (LocalizedGroupAlgebra G R) a c) (d : R) (hd : d ≠ 0)
      (F : Mat (Series R X) a c) (he : d • A = (F.map e).map φ) :
      QuotientRankLimit A (innerRank A) := by
    have hr := innerRank_le_of_smul_eq_map (φ.toRingHom.comp e) hd (F := F) he
    refine tendsto_order.mpr ⟨fun s hs => ?_, fun s hs =>
      Eventually.of_forall fun n => (normalizedRank_le_innerRank A _).trans_lt hs⟩
    have hs' : s < (innerRank F : ℝ) := hs.trans_le (by exact_mod_cast hr)
    have ht := (tendsto_order.mp (principalQuotientLimit p R hp G hG X b F)).1 s hs'
    filter_upwards [ht] with n hn
    rw [← normalizedRank_smul hd, he]
    exact hn
  constructor
  · intro A
    obtain ⟨F, hF⟩ := exists_series_matrix _ hp hG b A
    have hr : innerRank A ≤ innerRank F := hF ▸ innerRank_map_le e F
    have hb : innerRank (A.map φ) ≤ innerRank A := innerRank_map_le φ.toRingHom A
    refine ⟨tendsto_order.mpr ⟨fun s hs => ?_, fun s hs => ?_⟩, fun U => ?_⟩
    · subst A
      exact (tendsto_order.mp (principalQuotientLimit p R hp G hG X b F)).1 s
        (hs.trans_le (by exact_mod_cast hr))
    · exact Eventually.of_forall fun n =>
        ((normalizedRank_le_innerRank _ _).trans (Nat.cast_le.mpr hb)).trans_lt hs
    · exact (normalizedRank_le_innerRank _ _).trans (Nat.cast_le.mpr hb)
  · intro A
    obtain ⟨d, hd, M, hM⟩ := exists_smul_matrix_eq A
    obtain ⟨F, hF⟩ := exists_series_matrix _ hp hG b M
    rw [← hF] at hM
    exact ⟨h A d hd F hM, normalizedRank_le_innerRank A⟩

end B0183
