module

public import B0049.Median.Arcsin

@[expose] public section

namespace B0049

open Real Set

section Merge

variable {α : Type*} [DecidableEq α]

def fiberSum {γ : Type*} [DecidableEq γ] (P : Finset α) (ω : α → ℝ) (β : α → γ) (l : γ) : ℝ :=
  ∑ y ∈ P with β y = l, ω y

omit [DecidableEq α] in
theorem sum_filter_mem_fiberSum {γ : Type*} [DecidableEq γ] (P : Finset α) (ω : α → ℝ) (β : α → γ)
    (T : Finset γ) :
    ∑ y ∈ P with β y ∈ T, ω y = ∑ l ∈ T, fiberSum P ω β l := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := P.filter fun y ↦ β y ∈ T) (t := T) (g := β)
    (fun y hy ↦ (Finset.mem_filter.1 hy).2)]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  unfold fiberSum
  rw [Finset.filter_filter]
  congr 1
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, -, h⟩
    exact ⟨hy, h⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, by rw [h]; exact hl, h⟩

theorem exists_three_block_partition (P : Finset α) (ω : α → ℝ) (hω : ∀ y ∈ P, 0 ≤ ω y) {V : ℝ}
    (hV : 0 < V) (h1 : ∀ y ∈ P, ω y < V) (h2 : π ≤ ∑ y ∈ P, arcsin (ω y / V))
    (h3 : ∀ T : Finset α, ∑ y ∈ P with y ∈ T, ω y < V ∨ ∑ y ∈ P with y ∉ T, ω y < V) :
    ∃ γ : α → Fin 3, (∀ j, ∑ y ∈ P with γ y = j, ω y < V) ∧
      π ≤ ∑ j, arcsin ((∑ y ∈ P with γ y = j, ω y) / V) := by
  have hG0 : ∀ (β : α → α) l, 0 ≤ fiberSum P ω β l := fun β l ↦
    Finset.sum_nonneg fun y hy ↦ hω y (Finset.mem_filter.1 hy).1
  have hsplit : ∀ (β : α → α) (T : Finset α),
      ∑ y ∈ P with β y ∈ T, ω y < V ∨ ∑ y ∈ P with β y ∉ T, ω y < V := by
    intro β T
    have h := h3 (P.filter fun y ↦ β y ∈ T)
    have e1 : ∑ y ∈ P with y ∈ P.filter (fun y ↦ β y ∈ T), ω y =
        ∑ y ∈ P with β y ∈ T, ω y := by
      congr 1
      ext y
      simp only [Finset.mem_filter]
      tauto
    have e2 : ∑ y ∈ P with y ∉ P.filter (fun y ↦ β y ∈ T), ω y =
        ∑ y ∈ P with β y ∉ T, ω y := by
      congr 1
      ext y
      simp only [Finset.mem_filter]
      tauto
    rw [e1, e2] at h
    exact h
  have hcompl : ∀ (β : α → α) (T : Finset α),
      ∑ y ∈ P with β y ∉ T, ω y = ∑ l ∈ P.image β \ T, fiberSum P ω β l := by
    intro β T
    rw [← sum_filter_mem_fiberSum]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨hy, ⟨y, hy, rfl⟩, h⟩
    · rintro ⟨hy, -, h⟩
      exact ⟨hy, h⟩
  have hid : ∀ l ∈ P, fiberSum P ω id l = ω l := by
    intro l hl
    unfold fiberSum
    simp only [id]
    rw [Finset.filter_eq' P l, ite_eq_left hl, Finset.sum_singleton]
  have hex : ∃ n, ∃ β : α → α, (P.image β).card = n ∧
      (∀ l ∈ P.image β, fiberSum P ω β l < V) ∧
      π ≤ ∑ l ∈ P.image β, arcsin (fiberSum P ω β l / V) := by
    refine ⟨P.card, id, by rw [Finset.image_id], fun l hl ↦ ?_, ?_⟩
    · rw [Finset.image_id] at hl
      rw [hid l hl]
      exact h1 l hl
    · rw [Finset.image_id, Finset.sum_congr rfl fun l hl ↦ by rw [hid l hl]]
      exact h2
  classical
  obtain ⟨β, hcard, hlt, hsum⟩ := Nat.find_spec hex
  have hn3 : Nat.find hex ≤ 3 := by
    by_contra hcon
    push Not at hcon
    apply Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    set L := P.image β with hLdef
    have hL4 : 4 ≤ L.card := by omega
    have hpair : ∃ l1 ∈ L, ∃ l2 ∈ L, l1 ≠ l2 ∧ fiberSum P ω β l1 + fiberSum P ω β l2 ≤ V := by
      by_contra hcon2
      push Not at hcon2
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
      obtain ⟨b, hb⟩ := Finset.card_pos.1
        (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (L.erase a).card)
      obtain ⟨c, hc⟩ := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
          0 < ((L.erase a).erase b).card)
      obtain ⟨d, hd⟩ := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb,
          Finset.card_erase_of_mem ha]; omega : 0 < (((L.erase a).erase b).erase c).card)
      simp only [Finset.mem_erase] at hb hc hd
      rcases hsplit β {a, b} with h | h
      · rw [sum_filter_mem_fiberSum, Finset.sum_pair hb.1.symm] at h
        have := hcon2 a ha b hb.2 hb.1.symm
        linarith
      · rw [hcompl] at h
        have hsub : ({c, d} : Finset α) ⊆ L \ {a, b} := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff] at hy ⊢
          rcases hy with rfl | rfl
          · exact ⟨hc.2.2, by tauto⟩
          · exact ⟨hd.2.2.2, by tauto⟩
        have hle : fiberSum P ω β c + fiberSum P ω β d ≤ ∑ l ∈ L \ {a, b}, fiberSum P ω β l := by
          rw [← Finset.sum_pair hd.1.symm]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ hG0 β l
        have := hcon2 c hc.2.2 d hd.2.2.2 hd.1.symm
        linarith
    obtain ⟨l1, hl1, l2, hl2, hne, hle⟩ := hpair
    have hsub12 : ({l1, l2} : Finset α) ⊆ L :=
      Finset.insert_subset_iff.2 ⟨hl1, Finset.singleton_subset_iff.2 hl2⟩
    have hsplitL : ∑ l ∈ L, arcsin (fiberSum P ω β l / V) =
        arcsin (fiberSum P ω β l1 / V) + arcsin (fiberSum P ω β l2 / V) +
          ∑ l ∈ L \ {l1, l2}, arcsin (fiberSum P ω β l / V) := by
      rw [← Finset.sum_sdiff hsub12, Finset.sum_pair hne]
      ring
    have hlt12 : fiberSum P ω β l1 + fiberSum P ω β l2 < V := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hrest : ∑ l ∈ L \ {l1, l2}, fiberSum P ω β l < V := by
        rcases hsplit β {l1, l2} with h | h
        · rw [sum_filter_mem_fiberSum, Finset.sum_pair hne] at h
          linarith
        · rwa [hcompl] at h
      have hA : arcsin (fiberSum P ω β l1 / V) + arcsin (fiberSum P ω β l2 / V) ≤ π / 2 := by
        have h4 := arcsin_add_le (div_nonneg (hG0 β l1) hV.le) (div_nonneg (hG0 β l2) hV.le)
          (by rw [← add_div, heq, div_self hV.ne'])
        rwa [← add_div, heq, div_self hV.ne', arcsin_one] at h4
      have hB : ∑ l ∈ L \ {l1, l2}, arcsin (fiberSum P ω β l / V) < π / 2 := by
        have h4 := sum_arcsin_le (L \ {l1, l2}) (fun l ↦ fiberSum P ω β l / V)
          (fun l _ ↦ div_nonneg (hG0 β l) hV.le)
          (by rw [← Finset.sum_div, div_le_one hV]; exact hrest.le)
        have h5 : arcsin (∑ l ∈ L \ {l1, l2}, fiberSum P ω β l / V) < π / 2 := by
          rw [← Finset.sum_div]
          exact arcsin_lt_pi_div_two.2 ((div_lt_one hV).2 hrest)
        linarith
      linarith
    set β' : α → α := fun y ↦ if β y = l2 then l1 else β y with hβ'
    have himage : P.image β' = L.erase l2 := by
      ext l
      simp only [Finset.mem_image, Finset.mem_erase, hβ']
      constructor
      · rintro ⟨y, hy, rfl⟩
        split_ifs with h
        · exact ⟨hne, hl1⟩
        · exact ⟨h, Finset.mem_image_of_mem β hy⟩
      · rintro ⟨hl, hlL⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hlL
        exact ⟨y, hy, by rw [ite_eq_right hl]⟩
    have hG'1 : fiberSum P ω β' l1 = fiberSum P ω β l1 + fiberSum P ω β l2 := by
      have e : P.filter (fun y ↦ β' y = l1) = P.filter (fun y ↦ β y ∈ ({l1, l2} : Finset α)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hβ']
        by_cases h : β y = l2
        · simp [h]
        · simp [h]
      unfold fiberSum
      rw [e, sum_filter_mem_fiberSum, Finset.sum_pair hne]
      rfl
    have hG'o : ∀ l, l ≠ l1 → l ≠ l2 → fiberSum P ω β' l = fiberSum P ω β l := by
      intro l h1 h2
      unfold fiberSum
      congr 1
      ext y
      simp only [Finset.mem_filter, hβ']
      by_cases h : β y = l2
      · simp only [h, ite_true]
        constructor
        · rintro ⟨-, h'⟩
          exact absurd h'.symm h1
        · rintro ⟨-, h'⟩
          exact absurd h'.symm h2
      · simp only [h, ite_false]
    refine ⟨β', ?_, ?_, ?_⟩
    · rw [himage, Finset.card_erase_of_mem hl2, hcard]
    · intro l hl
      rw [himage] at hl
      obtain ⟨hl2', hlL⟩ := Finset.mem_erase.1 hl
      by_cases h : l = l1
      · rw [h, hG'1]
        exact hlt12
      · rw [hG'o l h hl2']
        exact hlt l hlL
    · rw [himage]
      have hmem1 : l1 ∈ L.erase l2 := Finset.mem_erase.2 ⟨hne, hl1⟩
      rw [← Finset.add_sum_erase _ _ hmem1, hG'1]
      have hrest : ∑ l ∈ (L.erase l2).erase l1, arcsin (fiberSum P ω β' l / V) =
          ∑ l ∈ L \ {l1, l2}, arcsin (fiberSum P ω β l / V) := by
        have e : (L.erase l2).erase l1 = L \ {l1, l2} := by
          ext l
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        rw [e]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        rw [hG'o l hl.2.1 hl.2.2]
      rw [hrest]
      have hsup := arcsin_add_le (div_nonneg (hG0 β l1) hV.le) (div_nonneg (hG0 β l2) hV.le)
        (by rw [← add_div, div_le_one hV]; exact hle)
      rw [← add_div] at hsup
      linarith
  set L := P.image β with hLdef
  have hL3 : L.card ≤ 3 := hcard ▸ hn3
  obtain ⟨e⟩ : Nonempty (L ↪ Fin 3) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hL3)
  set γ : α → Fin 3 := fun y ↦ if h : β y ∈ L then e ⟨β y, h⟩ else 0 with hγ
  have hγP : ∀ y (hy : y ∈ P), γ y = e ⟨β y, Finset.mem_image_of_mem β hy⟩ := by
    intro y hy
    rw [hγ]
    exact dite_eq_left (Finset.mem_image_of_mem β hy)
  have hfib : ∀ l (hl : l ∈ L), ∑ y ∈ P with γ y = e ⟨l, hl⟩, ω y = fiberSum P ω β l := by
    intro l hl
    unfold fiberSum
    congr 1
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, h⟩
      rw [hγP y hy] at h
      exact ⟨hy, congrArg Subtype.val (e.injective h)⟩
    · rintro ⟨hy, rfl⟩
      exact ⟨hy, hγP y hy⟩
  refine ⟨γ, fun j ↦ ?_, ?_⟩
  · by_cases hj : ∃ l : L, e l = j
    · obtain ⟨⟨l, hl⟩, rfl⟩ := hj
      rw [hfib l hl]
      exact hlt l hl
    · push Not at hj
      have : P.filter (fun y ↦ γ y = j) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hy h
        rw [hγP y hy] at h
        exact hj _ h
      rw [this, Finset.sum_empty]
      exact hV
  · calc π ≤ ∑ l ∈ L, arcsin (fiberSum P ω β l / V) := hsum
      _ = ∑ l : L, arcsin (fiberSum P ω β l / V) := (Finset.sum_coe_sort L _).symm
      _ = ∑ l : L, arcsin ((∑ y ∈ P with γ y = e l, ω y) / V) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hfib l.1 l.2]
      _ = ∑ j ∈ Finset.univ.map e, arcsin ((∑ y ∈ P with γ y = j, ω y) / V) :=
          (Finset.sum_map Finset.univ e
            (fun j ↦ arcsin ((∑ y ∈ P with γ y = j, ω y) / V))).symm
      _ ≤ ∑ j, arcsin ((∑ y ∈ P with γ y = j, ω y) / V) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
            arcsin_nonneg.2 (div_nonneg (Finset.sum_nonneg fun y hy ↦
              hω y (Finset.mem_filter.1 hy).1) hV.le)

end Merge

end B0049
