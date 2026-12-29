module

public import B0188.ProP.CosetCongruence

@[expose] public section

open B0176 B0183

namespace B0188

open IsLocalRing

universe u v

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a c : ℕ} (H : Subgroup G) (ho : IsOpen (H : Set G)) [CompactSpace H]
  (s : R) (hs : Irreducible s) (A : Mat (completedGroupAlgebra G R) a c)

include ho hs in
theorem elementaryExponentLimit_overgroup
    (hr : HasIntegralApproximation H (ResidueField R)) :
    ∃ l : Multiset ℕ, RankLimit (A.map (toLocalization G R)) ((l.card : ℝ) / H.index) ∧
      ElementaryExponentLimit s A H.index l := by
  classical
  by_cases hc : Nonempty (SeparatingChain G)
  · have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
    let e : Fin H.index ≃ G ⧸ H := (Finite.equivFin (G ⧸ H)).symm
    obtain ⟨B, he⟩ := exists_cosetRestriction H ho e A hc.some
    obtain ⟨d, hl, hu⟩ := rankLimit_of_residue hr (IsDiscreteValuationRing.not_a_field R) B
    obtain ⟨l, hcard, ht⟩ := exists_exponentCountLimit s hs B hr d hl hu
    have hd : RankLimit (A.map (toLocalization G R)) ((l.card : ℝ) / H.index) := by
      rw [hcard]
      exact rankLimit_of_restriction H ho A B (he.integralRank H e A B) hl
    exact ⟨l, hd, elementaryExponentLimit_of_congruence s hs A hd fun h =>
      congruenceLimit_cosetRestriction H ho e s A B he h (ht h)⟩
  · have hl : RankLimit (A.map (toLocalization G R))
        (((0 : Multiset ℕ).card : ℝ) / H.index) := fun ch => (hc ⟨ch⟩).elim
    exact ⟨0, hl, elementaryExponentLimit_of_congruence s hs A hl
      fun _ ch => (hc ⟨ch⟩).elim⟩

theorem freeOvergroupElementaryDivisors : Statements.FreeOvergroupElementaryDivisors := by
  intro p _ R _ _ _ _ s hs G _ _ _ _ _ H _ ho hH X b a c A
  apply elementaryExponentLimit_overgroup H ho s hs A
  intro m n M ch
  have : Countable X := b.countable_of_chain hH ch
  exact free_integral_approximation hH b (ResidueField R) M ch

end B0188
