module

public import B0183.ProP.FreeApproximation

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open Filter IsLocalRing Series

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  {R : Type u} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (hp : (p : R) ∈ I)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

theorem basisEvaluation_injective : Function.Injective (basisEvaluation I hp hG b) := by
  intro f g he
  ext w
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro h
  rw [SModEq.sub_mem]
  apply mem_adicLevel_self_iff.mpr
  obtain ⟨U, hU⟩ := exists_quotientSeriesEval_coeff_mem I hp hG b h w
  have hz : quotientSeriesEval I hp hG b U (f - g) = 0 := by
    rw [← quotientEvaluation_basisEvaluation, map_sub, he, sub_self, map_zero]
  exact hU _ hz

def magnusExpansion : completedGroupAlgebra G R ≃+* Series R X :=
  (RingEquiv.ofBijective (basisEvaluation I hp hG b)
    ⟨basisEvaluation_injective I hp hG b, basisEvaluation_surjective I hp hG b⟩).symm

theorem basisEvaluation_magnusExpansion (g : completedGroupAlgebra G R) :
    basisEvaluation I hp hG b (magnusExpansion I hp hG b g) = g :=
  (magnusExpansion I hp hG b).symm_apply_apply _

theorem magnusExpansion_scalar (s : R) :
    magnusExpansion I hp hG b (algebraMap R _ s) = C s := by
  apply basisEvaluation_injective I hp hG b
  rw [basisEvaluation_magnusExpansion]
  exact Subtype.ext (funext fun U => (quotientSeriesEval_C I hp hG b U s).symm)

theorem magnusExpansion_generator (x : X) :
    magnusExpansion I hp hG b (groupElement R (b.generators x)) = 1 + letter x := by
  apply basisEvaluation_injective I hp hG b
  rw [basisEvaluation_magnusExpansion, map_add, map_one]
  refine Subtype.ext (funext fun U => ?_)
  change MonoidAlgebra.single _ 1 = 1 + quotientSeriesEval I hp hG b U (letter x)
  rw [quotientSeriesEval_letter, add_comm, sub_add_cancel]
  rfl

theorem magnusApproximation : Statements.MagnusApproximation := by
  intro p _ R _ _ _ _ _ _ G _ _ _ _ _ hG X b
  have hp := natCast_mem_maximalIdeal p (R := R)
  let e := magnusExpansion (maximalIdeal R) hp hG b
  refine ⟨e, magnusExpansion_scalar _ hp hG b, magnusExpansion_generator _ hp hG b,
    fun A => ⟨exists_smul_matrix_eq A, fun s hs B hB => ?_⟩⟩
  let F := B.map e
  let K := FractionRing R
  let M := F.map (Series.mapRingHom (algebraMap R K))
  have he : F.map (basisEvaluation (maximalIdeal R) hp hG b) = B :=
    Matrix.ext fun i j => basisEvaluation_magnusExpansion _ hp hG b (B i j)
  obtain ⟨J, hJ⟩ := finiteSubalphabetRank M
  refine ⟨⟨rfl, fun L => innerRank_map_le (restrictRingHom L) M, J, hJ⟩, ?_, ?_⟩
  · rw [← quotientRankLimit_smul_iff hs, hB]
    obtain ⟨O, _, _, _, _, _, hO, N, hr, hN⟩ := exists_principal_series hp hG b F
    have h := principalQuotientLimit p O hO G hG X b N
    simp only [QuotientRankLimit, hr, funext hN, he] at h
    exact h
  · rw [← quotientRankBound_smul_iff hs, hB]
    intro U
    conv_lhs => rw [← he]
    by_cases hz : (p : R) = 0
    · exact normalizedRank_le_of_charP _ hp hG b hz F U
    · exact normalizedRank_le_of_mixed hp hG b hz F U

end B0183
