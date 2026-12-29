module

public import B0183.ProP.QuotientMinor

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra IsLocalRing MatrixRepresentation Submodule.IsPrincipal

universe u v

variable {R : Type u} [CommRing R] [IsDomain R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a c : ℕ}

def integralRank (A : Mat (completedGroupAlgebra G R) a c) :=
  normalizedRank (A.map (toLocalization G R))

theorem integralRank_map_le {S : Type*} [CommRing S] [IsDomain S] (φ : R →+* S)
    (A : Mat (completedGroupAlgebra G R) a c) (U : OpenNormalSubgroup G) :
    integralRank (A.map (mapCoefficients G φ)) U ≤ integralRank A U := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  let M := evaluate (integralRepresentation R U) A
  let ψ := (algebraMap S (FractionRing S)).comp φ
  have he : quotientMatrix ((A.map (mapCoefficients G φ)).map (toLocalization G S)) U =
      M.map ψ := by
    refine Matrix.ext fun i j => ?_
    simp only [quotientMatrix, Matrix.of_apply, Matrix.map_apply,
      fractionEvaluation_toLocalization, coeff_mapRingHom]
    change algebraMap S (FractionRing S) ((mapRingHom _ φ ((A i.1 j.1).val U)).coeff _) = _
    rw [coeff_mapRingHom]
    rfl
  unfold integralRank normalizedRank
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  change (quotientMatrix _ U).rank ≤ (quotientMatrix _ U).rank
  rw [he, quotientMatrix_integral]
  exact rank_map_le_of_injective ψ _ (IsFractionRing.injective R (FractionRing R)) M

variable [IsLocalRing R] [IsPrincipalIdealRing R]

theorem exists_integral_rank_lift (ch : SeparatingChain G) (s : R)
    (hs : ∀ a ∈ maximalIdeal R, s ∣ a) (hs' : s ∈ maximalIdeal R) (hs0 : s ≠ 0)
    (A : Mat (completedGroupAlgebra G R) a c) (U : OpenNormalSubgroup G)
    (k : ℕ) (hk : (k : ℝ) < integralRank A U) :
    ∃ (d : ℕ) (B : Mat (completedGroupAlgebra G R) (a + d) (c + d)),
      k + d < innerRank (B.map (mapCoefficients G (residue R))) ∧
      ∀ V, integralRank B V ≤ integralRank A V + d := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  obtain ⟨α, _, _, i, j, hq, hd⟩ := exists_quotient_minor U A k hk
  let M := evaluate (integralRepresentation R U) A
  have hex : ∃ h : ℕ, ¬ s ^ h ∣ (M.submatrix i j).det := by
    by_contra! h
    apply hd
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
      (maximalIdeal.isMaximal R).ne_top]
    refine (Submodule.mem_iInf _).mpr fun n => ?_
    obtain ⟨y, hy⟩ := h n
    change (M.submatrix i j).det ∈ maximalIdeal R ^ n
    rw [hy]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hs' n)
  obtain ⟨h, hh⟩ := hex
  obtain ⟨d, B, hB, hcomp⟩ := exists_rank_lift.{max u v, max u v, u, v, v}
    (mapCoefficients G (residue R)) (mapCoefficients_surjective hs hs' ch)
    _ (mapCoefficients_kernel hs hs0) (integralRepresentation R U)
    (integralRepresentation_scalar U s) hs0 h k A i j hq hh
  refine ⟨d, B, hB, fun V => ?_⟩
  let _ := Fintype.ofFinite (GroupQuotient V)
  have ha := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (K := FractionRing R) (mem_nonZeroDivisors_of_ne_zero hs0)
  have he := hcomp (localizedRepresentation R V) _ (localizedRepresentation_scalar V s) ha
  have hv : V.toSubgroup.index = Fintype.card (GroupQuotient V) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hv' : 0 < (V.toSubgroup.index : ℝ) := by rw [hv]; exact_mod_cast Fintype.card_pos
  unfold integralRank normalizedRank
  rw [div_le_iff₀ hv', add_mul, div_mul_cancel₀ _ hv'.ne', hv]
  change quotientRank (B.map (toLocalization G R)) V ≤
    quotientRank (A.map (toLocalization G R)) V + d * Fintype.card (GroupQuotient V) at he
  exact_mod_cast he

end B0183
