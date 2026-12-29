module

public import B0188.Statements.Auxiliary
public import B0188.ProP.HomologyLimit
public import B0183.ProP.OvergroupApproximation

@[expose] public section

open B0176 B0183

namespace B0188

open IsLocalRing

universe u v w z

theorem homologyAndBlockLimits_of_rankLimit {R : Type u} [CommRing R] [IsDomain R]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {q : ℕ} (hq : 0 < q)
    (hr : ∀ {i j : ℕ} (M : Mat (LocalizedGroupAlgebra G R) i j),
      ∃ r : ℕ, RankLimit M ((r : ℝ) / q)) : HomologyAndBlockLimits.{u, v, z} R G q := by
  refine ⟨fun {_ _ _} A B hab => homologyLimit_denominator A B hab hq hr, ?_⟩
  intro T _ d _ f a b P
  exact blockRankLimit_denominator hr f P

theorem freeOvergroupHomology : Statements.FreeOvergroupHomology := by
  intro p _ R _ _ _ _ _ G _ _ _ _ _ H _ ho hH X b
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
  apply homologyAndBlockLimits_of_rankLimit
  · rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  exact fun {_ _} M => rankLimit_free_overgroup H ho hH b M

theorem positiveCharacteristicHomology : Statements.PositiveCharacteristicHomology := by
  intro p _ R _ _ _ G _ _ _ _ _ hG a b c A B hab
  exact positiveCharacteristicHomologyLimit A B hab hG

theorem IsSylvesterDomain.of_equiv {S : Type u} {T : Type v} [Ring S] [Ring T]
    (e : S ≃+* T) (ht : IsSylvesterDomain T) : IsSylvesterDomain S := by
  have : Nontrivial T := ht.1
  refine ⟨e.symm.injective.nontrivial, fun {_ _ _} P Q hpq => ?_⟩
  have h := ht.2 (P.map e.toRingHom) (Q.map e.toRingHom) (by
    rw [← Matrix.map_mul, hpq]
    ext
    simp)
  rwa [innerRank_map_eq_of_leftInverse _ e.symm.toRingHom e.symm_apply_apply,
    innerRank_map_eq_of_leftInverse _ e.symm.toRingHom e.symm_apply_apply] at h

theorem freeHomology : Statements.FreeHomology := by
  intro p _ R _ _ _ _ _ G _ _ _ _ _ hG X b
  constructor
  · apply homologyAndBlockLimits_of_rankLimit Nat.zero_lt_one
    intro i j M
    obtain ⟨r, hr, _⟩ := noetherianFreeApproximation p R G hG X b M
    exact ⟨r, by simpa using hr⟩
  intro _ _
  exact IsSylvesterDomain.of_equiv
    (magnusExpansion (maximalIdeal R) (natCast_mem_maximalIdeal p) hG b)
    Series.isSylvesterDomain_principal

end B0188
