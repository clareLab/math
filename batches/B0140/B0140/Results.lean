module

public import B0140.Family.BaseSets
public import B0140.Valid.Main

@[expose] public section

namespace B0140

open B0047

theorem parityTable_mem_coverSpan_small (k : ℕ) (E : Finset (Label k)) (hne : E.Nonempty)
    (heven : E.card % 2 = 0) (h4 : E.card ≤ 4) : parityTable E ∈ coverSpan k := by
  have h1 := hne.card_pos
  rcases Nat.lt_or_ge E.card 4 with h | h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (show E.card = 2 by omega)
    exact parityTable_pair_mem_coverSpan hab
  · exact fourSets_mem_coverSpan
      (fun k E hc hb => parityTable_mem_coverSpan_base k E (by omega) hb)
      (fourSetMeasure E) k E (by omega) le_rfl

theorem saturatingStarsSpan (k : ℕ) : SaturatingStarsSpan k :=
  saturatingStarsSpan_of_parts parityTable_mem_coverSpan_small
    (fun k E heven hb => parityTable_mem_coverSpan_base k E heven hb)
    exists_pivotStarWeight_large k

theorem facetFamily :
    ∀ k : ℕ, IsHolographicEntropyInequality (familyF k) ∧
      ∀ t : Finset (Label k) → ℝ, IsSymTable t → familyF k t = 0 →
        t ∈ Submodule.span ℝ {s | IsMinCutTable s ∧ familyF k s = 0} :=
  facetFamily_of isHolographicEntropyInequality_familyF saturatingStarsSpan

theorem allPartyBoundaryViolation : Statements.AllPartyBoundaryViolation := fun k =>
  ⟨isHolographicEntropyInequality_familyF k, familyFailsAtBoundary_of saturatingStarsSpan k⟩

end B0140
