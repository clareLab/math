module

public import B0140.Family.Segments
public import B0140.Main

@[expose] public section

namespace B0140

open B0047

def saturatingStars (k : ℕ) : Submodule ℝ (Finset (Label k) → ℝ) :=
  Submodule.span ℝ
    {s | ∃ w : Label k → ℕ, (∀ x, w x ≤ k + 7) ∧ familyF k (starCut w) = 0 ∧ s = starCut w}

def parity1234 (k : ℕ) : Finset (Label k) → ℝ := parityTable (labelSet k {1, 2, 3, 4})

def coverSpan (k : ℕ) : Submodule ℝ (Finset (Label k) → ℝ) :=
  saturatingStars k ⊔ Submodule.span ℝ {parity1234 k}

theorem starCut_mem_coverSpan {k : ℕ} {w : Label k → ℕ} (hw : ∀ x, w x ≤ k + 7)
    (hF : familyF k (starCut w) = 0) : starCut w ∈ coverSpan k :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨w, hw, hF, rfl⟩)

section Pullback

variable {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']

omit [Fintype L] in
theorem preimageSet_inter_map {e : L' → L} (he : Function.Injective e) (X : Finset L)
    (E : Finset L') : (preimageSet e X ∩ E).map ⟨e, he⟩ = X ∩ E.map ⟨e, he⟩ := by
  ext x
  simp only [Finset.mem_map, Finset.mem_inter, preimageSet, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, ⟨hyX, hyE⟩, rfl⟩
    exact ⟨hyX, y, hyE, rfl⟩
  · rintro ⟨hx, y, hyE, rfl⟩
    exact ⟨y, ⟨hx, hyE⟩, rfl⟩

omit [Fintype L] in
theorem pullbackTable_parityTable {e : L' → L} (he : Function.Injective e) (E : Finset L') :
    pullbackTable e (parityTable E) = parityTable (E.map ⟨e, he⟩) := by
  funext X
  rw [pullbackTable, parityTable, parityTable, ← preimageSet_inter_map he, Finset.card_map]

def mapWeight (e : L' → L) (w : L' → ℕ) (x : L) : ℕ := ∑ y, if e y = x then w y else 0

omit [Fintype L] [DecidableEq L'] in
theorem mapWeight_apply {e : L' → L} (he : Function.Injective e) (w : L' → ℕ) (y : L') :
    mapWeight e w (e y) = w y := by
  rw [mapWeight, Finset.sum_eq_single y]
  · rw [ite_eq_left rfl]
  · intro b _ hb
    rw [ite_eq_right fun h => hb (he h)]
  · intro h
    exact absurd (Finset.mem_univ y) h

omit [Fintype L] [DecidableEq L'] in
theorem mapWeight_support {e : L' → L} (w : L' → ℕ) (x : L) (hx : mapWeight e w x ≠ 0) :
    ∃ y, e y = x := by
  by_contra hn
  push Not at hn
  exact hx (Finset.sum_eq_zero fun y _ => ite_eq_right (hn y))

omit [Fintype L] [DecidableEq L'] in
theorem mapWeight_le {e : L' → L} (he : Function.Injective e) {w : L' → ℕ} {B : ℕ}
    (hw : ∀ y, w y ≤ B) (x : L) : mapWeight e w x ≤ B := by
  by_cases hx : mapWeight e w x = 0
  · omega
  · obtain ⟨y, rfl⟩ := mapWeight_support w x hx
    rw [mapWeight_apply he]
    exact hw y

theorem starCut_mapWeight {e : L' → L} (he : Function.Injective e) (w : L' → ℕ) :
    starCut (mapWeight e w) = pullbackTable e (starCut w) := by
  have hcomp : mapWeight e w ∘ e = w := funext fun y => mapWeight_apply he w y
  rw [starCut_eq_pullbackTable he (mapWeight e w) (mapWeight_support w), hcomp]

def pullbackMap (e : L' → L) : (Finset L' → ℝ) →ₗ[ℝ] (Finset L → ℝ) where
  toFun := pullbackTable e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Pullback

theorem card_le_of_tailEmbedding {k' k : ℕ} {e : Label k' → Label k}
    (he : IsTailEmbedding e) : k' ≤ k := by
  have := Fintype.card_le_of_injective e he.1.injective
  simp only [Fintype.card_fin] at this
  omega

theorem labelSet_map {k' k : ℕ} {e : Label k' → Label k} (he : IsTailEmbedding e)
    {s : Finset ℕ} (hs : ∀ n ∈ s, n < 7) :
    (labelSet k' s).map ⟨e, he.1.injective⟩ = labelSet k s := by
  ext x
  simp only [Finset.mem_map, labelSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [he.2.1 y (hs _ hy)]
    exact hy
  · intro hx
    have h7 := hs _ hx
    refine ⟨⟨x.val, by omega⟩, hx, Fin.ext ?_⟩
    exact he.2.1 ⟨x.val, by omega⟩ h7

theorem coverSpan_pullback {k' k : ℕ} {e : Label k' → Label k} (he : IsTailEmbedding e)
    {g : Finset (Label k') → ℝ} (hg : g ∈ coverSpan k') : pullbackTable e g ∈ coverSpan k := by
  have hle : coverSpan k' ≤ (coverSpan k).comap (pullbackMap e) := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro s ⟨w, hw, hF, rfl⟩
      show pullbackTable e (starCut w) ∈ coverSpan k
      rw [← starCut_mapWeight he.1.injective]
      refine starCut_mem_coverSpan (mapWeight_le he.1.injective
        (fun y => (hw y).trans (by have := card_le_of_tailEmbedding he; omega))) ?_
      rw [starCut_mapWeight he.1.injective, he.familyF_pullbackTable, hF]
    · rintro s rfl
      show pullbackTable e (parity1234 k') ∈ coverSpan k
      rw [parity1234, pullbackTable_parityTable he.1.injective,
        labelSet_map he (by intro n hn; simp only [Finset.mem_insert,
          Finset.mem_singleton] at hn; omega)]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact hle hg

theorem parityTable_mem_coverSpan_of_map {k' k : ℕ} {e : Label k' → Label k}
    (he : IsTailEmbedding e) {E : Finset (Label k')} (hE : parityTable E ∈ coverSpan k') :
    parityTable (E.map ⟨e, he.1.injective⟩) ∈ coverSpan k := by
  rw [← pullbackTable_parityTable]
  exact coverSpan_pullback he hE

def baseLabel (k : ℕ) (x : Label 0) : Label k := ⟨x.val, by have := x.isLt; omega⟩

theorem isTailEmbedding_baseLabel (k : ℕ) : IsTailEmbedding (baseLabel k) :=
  ⟨fun _ _ h => Fin.lt_def.mpr (Fin.lt_def.mp h), fun _ _ => rfl, fun _ => rfl⟩

theorem parityTable_eq_natCast {L : Type} [DecidableEq L] (E : Finset L) :
    parityTable E = fun X => ((((X ∩ E).card % 2 : ℕ) : ℤ) : ℝ) := by
  funext X
  rw [parityTable]
  rcases Nat.mod_two_eq_zero_or_one (X ∩ E).card with h | h <;> simp [h]

theorem familyFInt_parity1234_zero :
    familyFInt 0 (fun X => (((X ∩ labelSet 0 {1, 2, 3, 4}).card % 2 : ℕ) : ℤ)) = -12 := by
  decide +kernel

theorem familyF_parity1234 (k : ℕ) : familyF k (parity1234 k) = -12 := by
  have h := isTailEmbedding_baseLabel k
  have hmap := labelSet_map h (s := {1, 2, 3, 4})
    (by intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega)
  rw [parity1234, ← hmap, ← pullbackTable_parityTable, h.familyF_pullbackTable,
    parityTable_eq_natCast, familyF_intCast, familyFInt_parity1234_zero]
  norm_num

open Classical in
theorem saturatingStarsSpan_of_cover (k : ℕ)
    (hcov : ∀ E : Finset (Label k), E.Nonempty → E.card % 2 = 0 →
      parityTable E ∈ coverSpan k) : SaturatingStarsSpan k := by
  let P : Finset (Label k → ℕ) := (Fintype.piFinset fun _ => Finset.range (k + 8)).filter
    fun w => familyF k (starCut w) = 0
  refine ⟨P, fun w hw => (Finset.mem_filter.mp hw).2, fun s hs hFs => ?_⟩
  have hF := isLinearMap_familyF k
  have hspan : Submodule.span ℝ
      {s | ∃ E : Finset (Label k), E.Nonempty ∧ E.card % 2 = 0 ∧ s = parityTable E} ≤
      coverSpan k := by
    refine Submodule.span_le.mpr ?_
    rintro s ⟨E, hne, he, rfl⟩
    exact hcov E hne he
  obtain ⟨a, ha, v, hv, rfl⟩ := Submodule.mem_sup.mp (hspan (mem_span_parityTable hs))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hker : saturatingStars k ≤ LinearMap.ker (IsLinearMap.mk' _ hF) :=
    Submodule.span_le.mpr fun s ⟨w, _, hw, hs⟩ => by
      rw [hs]
      exact LinearMap.mem_ker.mpr hw
  have hFa : familyF k a = 0 := LinearMap.mem_ker.mp (hker ha)
  rw [hF.map_add, hF.map_smul, smul_eq_mul, hFa, zero_add, familyF_parity1234] at hFs
  have hc : c = 0 := by linarith
  rw [hc, zero_smul, add_zero]
  refine Submodule.span_induction (p := fun x _ => ∃ μ : (Label k → ℕ) → ℝ,
    x = ∑ w ∈ P, μ w • starCut w) ?_ ?_ ?_ ?_ ha
  · rintro x ⟨w, hw, hFw, rfl⟩
    have hwP : w ∈ P := Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun x => Finset.mem_range.mpr (by have := hw x; omega), hFw⟩
    refine ⟨fun v => if v = w then 1 else 0, ?_⟩
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', ite_eq_left hwP]
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨μ, rfl⟩ ⟨ν, rfl⟩
    exact ⟨μ + ν, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
  · rintro r x _ ⟨μ, rfl⟩
    exact ⟨r • μ, by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]⟩

theorem exists_three_lt {α : Type} [LinearOrder α] {s : Finset α} (hs : 3 ≤ s.card) :
    ∃ x ∈ s, ∃ h ∈ s, ∃ y ∈ s, x < h ∧ h < y := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hrest : ((s.erase (s.min' hne)).erase (s.max' hne)).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_erase_le (s := s.erase (s.min' hne)) (a := s.max' hne)
    have h2 := Finset.pred_card_le_card_erase (s := s.erase (s.min' hne)) (a := s.max' hne)
    have h3 := Finset.card_erase_of_mem (Finset.min'_mem s hne)
    omega
  obtain ⟨h, hh⟩ := hrest
  obtain ⟨hmax, hh⟩ := Finset.mem_erase.mp hh
  obtain ⟨hmin, hh⟩ := Finset.mem_erase.mp hh
  exact ⟨s.min' hne, Finset.min'_mem s hne, h, hh, s.max' hne, Finset.max'_mem s hne,
    lt_of_le_of_ne (Finset.min'_le s h hh) (Ne.symm hmin),
    lt_of_le_of_ne (Finset.le_max' s h hh) hmax⟩

theorem exists_pivotStarWeight_of_chain {k : ℕ} {E : Finset (Label k)} (hm : 4 ≤ E.card)
    (hchain : 3 ≤ (E ∩ familyA k).card ∨ 3 ≤ (E ∩ familyB k).card) :
    ∃ h ∈ E, familyF k (starCut (pivotStarWeight E h)) = 0 := by
  rcases hchain with hA | hB
  · obtain ⟨x, hx, h, hh, y, hy, hxh, hhy⟩ := exists_three_lt hA
    exact ⟨h, (Finset.mem_inter.mp hh).1, familyF_pivotStarWeight_chainA hx hh hy hxh hhy hm⟩
  · obtain ⟨x, hx, h, hh, y, hy, hxh, hhy⟩ := exists_three_lt hB
    exact ⟨h, (Finset.mem_inter.mp hh).1, familyF_pivotStarWeight_chainB hx hh hy hxh hhy hm⟩

theorem parityTable_mem_coverSpan_of_pivotStarWeight {k : ℕ} {E : Finset (Label k)} {h : Label k}
    (hh : h ∈ E) (hm : 4 ≤ E.card) (heven : E.card % 2 = 0)
    (hW : familyF k (starCut (pivotStarWeight E h)) = 0)
    (hsub : ∀ E' : Finset (Label k), E' ⊂ E → E'.Nonempty → E'.card % 2 = 0 →
      parityTable E' ∈ coverSpan k) :
    parityTable E ∈ coverSpan k := by
  refine parityTable_mem_of_pivotStarWeight hh hm heven (starCut_mem_coverSpan (fun x => ?_) hW)
    (fun q hq => ?_) hsub
  · have hc : E.card ≤ k + 7 := by
      have := Finset.card_le_univ E
      simpa using this
    unfold pivotStarWeight
    split_ifs <;> omega
  · have hqh := Finset.ne_of_mem_erase hq
    rw [parityTable_pair_eq_starCut hqh.symm]
    refine starCut_mem_coverSpan (fun x => ?_) (familyF_pair k hqh.symm)
    unfold indicatorWeight
    split_ifs <;> omega

def IsBaseSet {k : ℕ} (E : Finset (Label k)) : Prop := ∀ x ∈ E, x.val < 7

theorem saturatingStarsSpan_of_parts
    (hsmall : ∀ k (E : Finset (Label k)), E.Nonempty → E.card % 2 = 0 → E.card ≤ 4 →
      parityTable E ∈ coverSpan k)
    (hbase : ∀ k (E : Finset (Label k)), E.card % 2 = 0 → IsBaseSet E →
      parityTable E ∈ coverSpan k)
    (hheavy : ∀ k (E : Finset (Label k)), 6 ≤ E.card → E.card % 2 = 0 → ¬ IsBaseSet E →
      (E ∩ familyA k).card ≤ 2 → (E ∩ familyB k).card ≤ 2 →
      ∃ h ∈ E, familyF k (starCut (pivotStarWeight E h)) = 0)
    (k : ℕ) : SaturatingStarsSpan k := by
  refine saturatingStarsSpan_of_cover k fun E => ?_
  induction E using Finset.strongInduction with
  | H E ih =>
    intro hne heven
    by_cases h4 : E.card ≤ 4
    · exact hsmall k E hne heven h4
    by_cases hb : IsBaseSet E
    · exact hbase k E heven hb
    have hsub : ∀ E' : Finset (Label k), E' ⊂ E → E'.Nonempty → E'.card % 2 = 0 →
        parityTable E' ∈ coverSpan k := fun E' hE' hne' he' => ih E' hE' hne' he'
    have h6 : 6 ≤ E.card := by omega
    obtain ⟨h, hh, hW⟩ : ∃ h ∈ E, familyF k (starCut (pivotStarWeight E h)) = 0 := by
      by_cases hc : 3 ≤ (E ∩ familyA k).card ∨ 3 ≤ (E ∩ familyB k).card
      · exact exists_pivotStarWeight_of_chain (by omega) hc
      · push Not at hc
        exact hheavy k E h6 heven hb (by omega) (by omega)
    exact parityTable_mem_coverSpan_of_pivotStarWeight hh (by omega) heven hW hsub

end B0140
