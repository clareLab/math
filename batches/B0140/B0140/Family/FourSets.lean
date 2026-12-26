module

public import B0140.Family.FiveStar
public import B0140.Family.FourData
public import B0140.Family.LargeSets
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace B0140

open B0047

def pivotTwoWeight {L : Type} [DecidableEq L] (Q : Finset L) (h x : L) : ℕ :=
  if x = h then 2 else if x ∈ Q then 1 else 0

instance {k : ℕ} (E : Finset (Label k)) : Decidable (IsBaseSet E) :=
  inferInstanceAs (Decidable (∀ x ∈ E, x.val < 7))

def fourSetMeasure {k : ℕ} (E : Finset (Label k)) : ℕ :=
  if IsBaseSet E then 0 else 2 * tailCount E + if ∃ x ∈ E, x.val = 2 then 0 else 1

def tailMeasure (n mL m : ℕ) : ℕ :=
  if bitCount n (m &&& mL) = 0 then 0
  else 2 * bitCount n (m &&& mL) + if m.testBit 2 then 0 else 1

theorem isBaseSet_iff_tailCount {k : ℕ} (E : Finset (Label k)) :
    IsBaseSet E ↔ tailCount E = 0 := by
  rw [tailCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [IsBaseSet, not_le]

theorem fourSetMeasure_bitSet (k m : ℕ) :
    fourSetMeasure (bitSet (k + 7) m) = tailMeasure (k + 7) (finsetMask (tailSet k)) m := by
  have h2 : (∃ x ∈ bitSet (k + 7) m, x.val = 2) ↔ m.testBit 2 = true := by
    constructor
    · rintro ⟨x, hx, hx2⟩
      rw [← hx2]
      exact mem_bitSet.mp hx
    · intro h
      exact ⟨⟨2, by omega⟩, mem_bitSet.mpr h, rfl⟩
  unfold fourSetMeasure tailMeasure
  rw [← tailCount_bitSet]
  by_cases hb : IsBaseSet (bitSet (k + 7) m)
  · rw [ite_eq_left hb, ite_eq_left ((isBaseSet_iff_tailCount _).mp hb)]
  · rw [ite_eq_right hb, ite_eq_right (mt (isBaseSet_iff_tailCount _).mpr hb)]
    by_cases h : m.testBit 2 = true
    · rw [ite_eq_left (h2.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt h2.mp h), ite_eq_right h]

def fourVerify (n mL : ℕ) (L R : List (ℕ × ℕ)) (m c h : ℕ) : Bool :=
  starCheck n (bitCount n m - 3) m h L R ||
    (!m.testBit c && decide (c < n) && starCheck n 2 (m ||| 2 ^ c) h L R &&
      (List.range n).all fun x => !m.testBit x ||
        (decide (tailMeasure n mL ((m ||| 2 ^ c) ^^^ 2 ^ x) < tailMeasure n mL m) ||
          starCheck n (bitCount n ((m ||| 2 ^ c) ^^^ 2 ^ x) - 3) ((m ||| 2 ^ c) ^^^ 2 ^ x) c L R))

def fourCondition (k mL m : ℕ) : Bool :=
  decide (bitCount (k + 7) m = 4) && decide (1 ≤ bitCount (k + 7) (m &&& mL)) &&
    decide (k ≤ 2 * bitCount (k + 7) (m &&& mL))

def fourHigh (k hm : ℕ) : Bool :=
  decide (1 ≤ bitCount (k + 7) hm) && decide (k ≤ 2 * bitCount (k + 7) hm) &&
    decide (bitCount (k + 7) hm ≤ 4)

def fourCheck (k : ℕ) (L R : List (ℕ × ℕ)) (mL : ℕ) (rows : List (List (ℕ × ℕ × ℕ))) : Bool :=
  coverRows Prod.fst (fourCondition k mL) (highMasks k (fourHigh k)) rows &&
    rows.all fun row => row.all fun e => fourVerify (k + 7) mL L R e.1 e.2.1 e.2.2

set_option maxHeartbeats 0 in
theorem fourCheck_true (k : ℕ) (hk : k ≤ 8) :
    fourCheck k (termMasks (familyLeft k)) (termMasks (familyRight k))
      (finsetMask (tailSet k)) (fourRows k) = true := by
  interval_cases k <;> decide +kernel

def FourSetConclusion (k : ℕ) (E : Finset (Label k)) : Prop :=
  (∃ h ∈ E, familyFInt k (fun X => (starCutNat (pivotStarWeight E h) X : ℤ)) = 0) ∨
    ∃ c, c ∉ E ∧ ∃ h ∈ insert c E,
      familyFInt k (fun X => (starCutNat (pivotTwoWeight (insert c E) h) X : ℤ)) = 0 ∧
      ∀ x ∈ E, fourSetMeasure ((insert c E).erase x) < fourSetMeasure E ∨
        ∃ h' ∈ (insert c E).erase x, familyFInt k
          (fun X => (starCutNat (pivotStarWeight ((insert c E).erase x) h') X : ℤ)) = 0

theorem fourVerify_sound {k m c h : ℕ} (hk : k + 7 < 256)
    (hz : fourVerify (k + 7) (finsetMask (tailSet k)) (termMasks (familyLeft k))
      (termMasks (familyRight k)) m c h = true) : FourSetConclusion k (bitSet (k + 7) m) := by
  unfold FourSetConclusion
  unfold fourVerify at hz
  rw [Bool.or_eq_true] at hz
  rcases hz with hz | hz
  · left
    obtain ⟨x, hx, hF⟩ := exists_star_of_starCheck hk hz
    rw [← card_bitSet] at hF
    exact ⟨x, hx, hF⟩
  right
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨hcm, hc⟩, hfive⟩, hall⟩ := hz
  have hins : bitSet (k + 7) (m ||| 2 ^ c) = insert ⟨c, hc⟩ (bitSet (k + 7) m) :=
    bitSet_or_two_pow _ _ ⟨c, hc⟩
  have hcE : (⟨c, hc⟩ : Label k) ∉ bitSet (k + 7) m := by
    rw [mem_bitSet]
    simp [hcm]
  refine ⟨⟨c, hc⟩, hcE, ?_⟩
  obtain ⟨h, hh, hF⟩ := exists_star_of_starCheck hk hfive
  rw [hins] at hh hF
  refine ⟨h, hh, hF, fun x hx => ?_⟩
  have hxq : x ∈ bitSet (k + 7) (m ||| 2 ^ c) := by
    rw [hins]
    exact Finset.mem_insert_of_mem hx
  have hera := bitSet_xor_two_pow hxq
  rw [hins] at hera
  rcases hall x.val x.isLt with hx' | hx' | hx'
  · exact absurd (mem_bitSet.mp hx) (by simp [hx'])
  · left
    rw [← hera, fourSetMeasure_bitSet, fourSetMeasure_bitSet]
    exact hx'
  · right
    obtain ⟨h', hh', hF'⟩ := exists_star_of_starCheck hk hx'
    rw [← card_bitSet] at hF'
    rw [hera] at hh' hF'
    exact ⟨h', hh', hF'⟩

theorem fourSets_small (k : ℕ) (hk : k ≤ 8) : ∀ E : Finset (Label k),
    E.card = 4 → (∃ x ∈ E, 7 ≤ x.val) → k ≤ 2 * tailCount E →
      (∃ h ∈ E, familyFInt k (fun X => (starCutNat (pivotStarWeight E h) X : ℤ)) = 0) ∨
      ∃ c, c ∉ E ∧ ∃ h ∈ insert c E,
        familyFInt k (fun X => (starCutNat (pivotTwoWeight (insert c E) h) X : ℤ)) = 0 ∧
        ∀ x ∈ E, fourSetMeasure ((insert c E).erase x) < fourSetMeasure E ∨
          ∃ h' ∈ (insert c E).erase x, familyFInt k
            (fun X => (starCutNat (pivotStarWeight ((insert c E).erase x) h') X : ℤ)) = 0 := by
  intro E h4 hnb hk'
  have hE := bitSet_finsetMask E
  have hc : E.card = bitCount (k + 7) (finsetMask E) := by rw [← card_bitSet, hE]
  have hLc : tailCount E = bitCount (k + 7) (finsetMask E &&& finsetMask (tailSet k)) := by
    rw [← tailCount_bitSet, hE]
  have hL1 : 1 ≤ tailCount E := by
    obtain ⟨x, hx, h7⟩ := hnb
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, h7⟩⟩
  have hcond : fourCondition k (finsetMask (tailSet k)) (finsetMask E) = true := by
    simp only [fourCondition, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hH := bitCount_high E
  have hHle : tailCount E ≤ E.card := Finset.card_filter_le _ _
  have hgood : fourHigh k (finsetMask (E.filter fun x => 7 ≤ x.val)) = true := by
    simp only [fourHigh, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hcheck := fourCheck_true k hk
  rw [fourCheck, Bool.and_eq_true] at hcheck
  obtain ⟨row, hrow, e, he, hkey⟩ := exists_key_of_cover hcheck.1 E hgood hcond
  have hv := List.all_eq_true.mp (List.all_eq_true.mp hcheck.2 row hrow) e he
  beta_reduce at hv
  rw [hkey] at hv
  have h := fourVerify_sound (by omega) hv
  rw [hE] at h
  exact h

section FiveStar

variable {L : Type} [Fintype L] [DecidableEq L] [LinearOrder L]

theorem parityTable_mem_of_pivotTwoWeight {S : Submodule ℝ (Finset L → ℝ)} {Q : Finset L}
    {h c : L} (hQ : Q.card = 5) (hh : h ∈ Q) (hc : c ∈ Q)
    (hstar : starCut (pivotTwoWeight Q h) ∈ S)
    (hpair : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → parityTable {a, b} ∈ S)
    (hother : ∀ x ∈ Q, x ≠ c → parityTable (Q.erase x) ∈ S) :
    parityTable (Q.erase c) ∈ S := by
  have hcard : (Q.erase h).card = 4 := by rw [Finset.card_erase_of_mem hh, hQ]
  set o := (Q.erase h).orderEmbOfFin hcard
  let ι : Fin 5 → L := Fin.cons h fun j => o j
  have hι0 : ι 0 = h := rfl
  have hιs : ∀ j : Fin 4, ι j.succ = o j := fun j => rfl
  have hrange : ∀ y, y ∈ Q ↔ ∃ i, ι i = y := by
    intro y
    constructor
    · intro hy
      by_cases hyh : y = h
      · exact ⟨0, hyh.symm⟩
      · have hy' : y ∈ (Set.range o) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_erase.mpr ⟨hyh, hy⟩
        obtain ⟨j, hj⟩ := hy'
        exact ⟨j.succ, hj⟩
    · rintro ⟨i, rfl⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact hh
      · exact Finset.mem_of_mem_erase (Finset.orderEmbOfFin_mem _ hcard j)
  have hι : Function.Injective ι := by
    refine Fin.cons_injective_iff.mpr ⟨fun ⟨j, hj⟩ => ?_, o.injective⟩
    have := Finset.orderEmbOfFin_mem _ hcard j
    have hj' : (Q.erase h).orderEmbOfFin hcard j = h := hj
    rw [hj'] at this
    exact (Finset.notMem_erase h Q) this
  have hmap : ∀ i, (Finset.univ.erase i).map ⟨ι, hι⟩ = Q.erase (ι i) := by
    intro i
    ext y
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨fun h' => ha (hι h'), (hrange _).mpr ⟨a, rfl⟩⟩
    · rintro ⟨hne, hy⟩
      obtain ⟨a, rfl⟩ := (hrange y).mp hy
      exact ⟨a, fun h' => hne (by rw [h']), rfl⟩
  have hext : mapWeight ι fiveStarWeight = pivotTwoWeight Q h := by
    funext x
    by_cases hx : ∃ i, ι i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [mapWeight_apply hι]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [hι0, pivotTwoWeight, ite_eq_left rfl]
        rfl
      · have hne : ι j.succ ≠ h := fun h' => Fin.succ_ne_zero j (hι (h'.trans hι0.symm))
        rw [pivotTwoWeight, ite_eq_right hne, ite_eq_left ((hrange _).mpr ⟨_, rfl⟩)]
        fin_cases j <;> rfl
    · have hxQ : x ∉ Q := fun h' => hx ((hrange x).mp h')
      have hxh : x ≠ h := fun h' => hx ⟨0, h'.symm⟩
      rw [pivotTwoWeight, ite_eq_right hxh, ite_eq_right hxQ]
      exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h' => hx ⟨y, h'⟩
  obtain ⟨j, hj⟩ := (hrange c).mp hc
  have h1 := parityTable_mem_of_fiveStarWeight hι j (by rw [hext]; exact hstar)
    (fun a b hab => hpair _ ((hrange _).mpr ⟨a, rfl⟩) _ ((hrange _).mpr ⟨b, rfl⟩)
      fun h' => (ne_of_lt hab) (hι h'))
    (fun j' hj' => by
      rw [hmap]
      exact hother _ ((hrange _).mpr ⟨j', rfl⟩) fun h' => hj' (hι (h'.trans hj.symm)))
  rw [hmap, hj] at h1
  exact h1

end FiveStar

theorem parityTable_pair_mem_coverSpan {k : ℕ} {i j : Label k} (hij : i ≠ j) :
    parityTable {i, j} ∈ coverSpan k := by
  rw [parityTable_pair_eq_starCut hij]
  refine starCut_mem_coverSpan (fun x => ?_) (familyF_pair k hij)
  unfold indicatorWeight
  split_ifs <;> omega

theorem parityTable_mem_coverSpan_of_four {k : ℕ} {E : Finset (Label k)} (hc : E.card = 4)
    {h : Label k} (hh : h ∈ E) (hF : familyF k (starCut (pivotStarWeight E h)) = 0) :
    parityTable E ∈ coverSpan k := by
  refine parityTable_mem_coverSpan_of_pivotStarWeight hh (by omega) (by omega) hF ?_
  intro E' hE' hne he'
  have h1 := hne.card_pos
  have hlt := Finset.card_lt_card hE'
  have h2 : E'.card = 2 := by omega
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
  exact parityTable_pair_mem_coverSpan hab

theorem fourSetMeasure_map {k' k : ℕ} {e : Label k' → Label k} (he : IsTailEmbedding e)
    (E : Finset (Label k')) : fourSetMeasure (E.map ⟨e, he.1.injective⟩) = fourSetMeasure E := by
  simp only [fourSetMeasure, isBaseSet_map_iff he, tailCount_map he, labelTwo_mem_map_iff he]

theorem one_le_tailCount {k : ℕ} {E : Finset (Label k)} (hb : ¬ IsBaseSet E) :
    1 ≤ tailCount E := by
  unfold IsBaseSet at hb
  push Not at hb
  obtain ⟨x, hx, h7⟩ := hb
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, h7⟩⟩

theorem fourSets_mem_coverSpan
    (hbase : ∀ k (E : Finset (Label k)), E.card = 4 → IsBaseSet E → parityTable E ∈ coverSpan k) :
    ∀ n k (E : Finset (Label k)), E.card = 4 → fourSetMeasure E ≤ n →
      parityTable E ∈ coverSpan k := by
  intro n
  induction n with
  | zero =>
    intro k E hc hm
    by_cases hb : IsBaseSet E
    · exact hbase k E hc hb
    · have := one_le_tailCount hb
      rw [fourSetMeasure, ite_eq_right hb] at hm
      split_ifs at hm <;> omega
  | succ n ih =>
    intro k E hc hm
    by_cases hb : IsBaseSet E
    · exact hbase k E hc hb
    obtain ⟨k', e, he, E', rfl, hk'⟩ := exists_dense k E
    refine parityTable_mem_coverSpan_of_map he ?_
    rw [Finset.card_map] at hc
    rw [isBaseSet_map_iff he] at hb
    rw [fourSetMeasure_map he] at hm
    have hk8 : k' ≤ 8 := by
      have := Finset.card_filter_le E' fun x => 7 ≤ x.val
      unfold tailCount at hk'
      omega
    have hnb : ∃ x ∈ E', 7 ≤ x.val := by
      unfold IsBaseSet at hb
      push Not at hb
      exact hb
    rcases fourSets_small k' hk8 E' hc hnb hk' with ⟨h, hh, hF⟩ | ⟨c, hcE, h, hh, hF, hrest⟩
    · rw [← Int.cast_eq_zero (α := ℝ), ← familyF_starCut] at hF
      exact parityTable_mem_coverSpan_of_four hc hh hF
    · have hQ : (insert c E').card = 5 := by rw [Finset.card_insert_of_notMem hcE, hc]
      have he' : (insert c E').erase c = E' := Finset.erase_insert hcE
      rw [← he']
      refine parityTable_mem_of_pivotTwoWeight hQ hh (Finset.mem_insert_self c E') ?_ ?_ ?_
      · refine starCut_mem_coverSpan (fun x => ?_) ?_
        · unfold pivotTwoWeight
          split_ifs <;> omega
        · rw [familyF_starCut, hF, Int.cast_zero]
      · intro a _ b _ hab
        exact parityTable_pair_mem_coverSpan hab
      · intro x hx hxc
        have hxE : x ∈ E' := (Finset.mem_insert.mp hx).resolve_left hxc
        have hc4 : ((insert c E').erase x).card = 4 := by
          rw [Finset.card_erase_of_mem hx, hQ]
        rcases hrest x hxE with hlt | ⟨h', hh', hF'⟩
        · exact ih k' _ hc4 (by omega)
        · rw [← Int.cast_eq_zero (α := ℝ), ← familyF_starCut] at hF'
          exact parityTable_mem_coverSpan_of_four hc4 hh' hF'

end B0140
