module

public import B0140.Family.Enumeration
public import B0140.Family.LargeData

@[expose] public section

namespace B0140

open B0047

def largeCondition (k mA mB mL m : ℕ) : Bool :=
  decide (6 ≤ bitCount (k + 7) m) && decide (bitCount (k + 7) m % 2 = 0) &&
    decide (1 ≤ bitCount (k + 7) (m &&& mL)) && decide (bitCount (k + 7) (m &&& mA) ≤ 2) &&
    decide (bitCount (k + 7) (m &&& mB) ≤ 2) && decide (k ≤ 2 * bitCount (k + 7) (m &&& mL))

def largeHigh (k mA mB hm : ℕ) : Bool :=
  decide (1 ≤ bitCount (k + 7) hm) && decide (k ≤ 2 * bitCount (k + 7) hm) &&
    decide (bitCount (k + 7) (hm &&& mA) ≤ 2) && decide (bitCount (k + 7) (hm &&& mB) ≤ 2)

def largeCheck (k : ℕ) (L R : List (ℕ × ℕ)) (mA mB mL : ℕ) (rows : List (List (ℕ × ℕ))) :
    Bool :=
  coverRows Prod.fst (largeCondition k mA mB mL) (highMasks k (largeHigh k mA mB)) rows &&
    rows.all fun row => row.all fun e => starCheck (k + 7) (bitCount (k + 7) e.1 - 3) e.1 e.2 L R

set_option maxHeartbeats 0 in
theorem largeCheck_true (k : ℕ) (hk : k ≤ 8) :
    largeCheck k (termMasks (familyLeft k)) (termMasks (familyRight k)) (finsetMask (familyA k))
      (finsetMask (familyB k)) (finsetMask (tailSet k)) (largeRows k) = true := by
  interval_cases k <;> decide +kernel

theorem largeSets_small (k : ℕ) (hk : k ≤ 8) : ∀ E : Finset (Label k),
    6 ≤ E.card → E.card % 2 = 0 → (∃ x ∈ E, 7 ≤ x.val) → (E ∩ familyA k).card ≤ 2 →
      (E ∩ familyB k).card ≤ 2 → k ≤ 2 * tailCount E →
        ∃ h ∈ E, familyFInt k (fun X => (starCutNat (pivotStarWeight E h) X : ℤ)) = 0 := by
  intro E h6 heven hnb hA hB hk'
  have hE := bitSet_finsetMask E
  have hc : E.card = bitCount (k + 7) (finsetMask E) := by rw [← card_bitSet, hE]
  have hAc :
      (E ∩ familyA k).card = bitCount (k + 7) (finsetMask E &&& finsetMask (familyA k)) := by
    rw [← card_inter_bitSet, hE]
  have hBc :
      (E ∩ familyB k).card = bitCount (k + 7) (finsetMask E &&& finsetMask (familyB k)) := by
    rw [← card_inter_bitSet, hE]
  have hLc : tailCount E = bitCount (k + 7) (finsetMask E &&& finsetMask (tailSet k)) := by
    rw [← tailCount_bitSet, hE]
  have hL1 : 1 ≤ tailCount E := by
    obtain ⟨x, hx, h7⟩ := hnb
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, h7⟩⟩
  have hcond : largeCondition k (finsetMask (familyA k)) (finsetMask (familyB k))
      (finsetMask (tailSet k)) (finsetMask E) = true := by
    simp only [largeCondition, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega
  have hH := bitCount_high E
  have hHA := bitCount_high_inter E (familyA k)
  have hHB := bitCount_high_inter E (familyB k)
  have hgood : largeHigh k (finsetMask (familyA k)) (finsetMask (familyB k))
      (finsetMask (E.filter fun x => 7 ≤ x.val)) = true := by
    simp only [largeHigh, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> omega
  have hcheck := largeCheck_true k hk
  rw [largeCheck, Bool.and_eq_true] at hcheck
  obtain ⟨row, hrow, e, he, hkey⟩ := exists_key_of_cover hcheck.1 E hgood hcond
  have hv := List.all_eq_true.mp (List.all_eq_true.mp hcheck.2 row hrow) e he
  beta_reduce at hv
  rw [hkey] at hv
  obtain ⟨h, hh, hF⟩ := exists_star_of_starCheck (by omega) hv
  rw [← card_bitSet, hE] at hF
  rw [hE] at hh
  exact ⟨h, hh, hF⟩

theorem familyF_starCut_map {k' k : ℕ} {e : Label k' → Label k} (he : IsTailEmbedding e)
    (w : Label k → ℕ) (hw : ∀ x, w x ≠ 0 → ∃ y, e y = x) :
    familyF k (starCut w) = familyF k' (starCut (w ∘ e)) := by
  rw [starCut_eq_pullbackTable he.1.injective w hw, he.familyF_pullbackTable]

theorem pivotStarWeight_map {k' k : ℕ} {e : Label k' → Label k} (he : IsTailEmbedding e)
    (E : Finset (Label k')) (h : Label k') :
    pivotStarWeight (E.map ⟨e, he.1.injective⟩) (e h) ∘ e = pivotStarWeight E h := by
  funext y
  simp only [Function.comp_apply, pivotStarWeight, Finset.card_map, he.1.injective.eq_iff,
    Finset.mem_map, Function.Embedding.coeFn_mk, exists_eq_right]

theorem pivotStarWeight_support {k : ℕ} {E : Finset (Label k)} {h x : Label k}
    (hx : pivotStarWeight E h x ≠ 0) : x = h ∨ x ∈ E := by
  unfold pivotStarWeight at hx
  split_ifs at hx with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl hx

theorem exists_pivotStarWeight_large (k : ℕ) (E : Finset (Label k)) (h6 : 6 ≤ E.card)
    (heven : E.card % 2 = 0) (hb : ¬ IsBaseSet E) (hA : (E ∩ familyA k).card ≤ 2)
    (hB : (E ∩ familyB k).card ≤ 2) : ∃ h ∈ E, familyF k (starCut (pivotStarWeight E h)) = 0 := by
  obtain ⟨k', e, he, E', rfl, hk'⟩ := exists_dense k E
  rw [Finset.card_map] at h6 heven
  rw [isBaseSet_map_iff he] at hb
  rw [card_inter_familyA_map he] at hA
  rw [card_inter_familyB_map he] at hB
  have hk8 : k' ≤ 8 := by
    have := tailCount_le_card_inter E'
    omega
  have hnb : ∃ x ∈ E', 7 ≤ x.val := by
    unfold IsBaseSet at hb
    push Not at hb
    exact hb
  obtain ⟨h, hh, hF⟩ := largeSets_small k' hk8 E' h6 heven hnb hA hB hk'
  refine ⟨e h, Finset.mem_map_of_mem _ hh, ?_⟩
  rw [familyF_starCut_map he, pivotStarWeight_map he, familyF_starCut, hF, Int.cast_zero]
  intro x hx
  rcases pivotStarWeight_support hx with rfl | hx'
  · exact ⟨h, rfl⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx'
    exact ⟨y, rfl⟩

end B0140
