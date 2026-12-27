module

public import B0055.Symmetrise
public import Mathlib.Combinatorics.Enumerative.Composition

@[expose] public section

namespace B0169

open Finset Function B0055

open scoped Classical

section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem card_filter_add_card_filter_le (n : ℕ) (hn : n ≤ d) :
    (univ.filter fun J : Finset (Fin d) => d + 1 - n ≤ J.card).card +
      (univ.filter fun J : Finset (Fin d) => J.card = d - n).card ≤
    (univ.filter fun J : Finset (Fin d) => d + 1 - (n + 1) ≤ J.card).card := by
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun J _ => ?_
  split_ifs <;> omega

theorem symmetrise_blocks_card (o : Option ℕ) (W : Set V) {T : (Fin d → V) → K}
    (hT : IsMultilinearOn univ T) (hTs : IsSymmetricOn univ T) (hTc : InClass o univ T)
    (w : ℕ) : ∀ n : ℕ, n ≤ d + 1 → ∀ {ι : Type} [Fintype ι] (t : ι → Term K V d),
      IsExpansion W T w t →
      ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
        Fintype.card κ + 1 ≤ (Fintype.card ι + 1) ^
          (3 ^ (univ.filter fun J : Finset (Fin d) => d + 1 - n ≤ J.card).card) ∧
        IsExpansion W T w t' ∧
        ∀ J : Finset (Fin d), d + 1 - n ≤ J.card → HasSymmetricFactor o t' J := by
  intro n
  induction n with
  | zero =>
    intro _ ι _ t ht
    refine ⟨ι, inferInstance, t, ?_, ht, fun J hJ => ?_⟩
    · have h0 : (univ.filter fun J : Finset (Fin d) => d + 1 - 0 ≤ J.card) = ∅ := by
        refine filter_false_of_mem fun J _ => ?_
        have := card_le_of_fin J
        omega
      rw [h0, card_empty, pow_zero, pow_one]
    · have := card_le_of_fin J
      omega
  | succ n ih =>
    intro hn ι _ t ht
    obtain ⟨κ, _, t₁, hc₁, ht₁, hs₁⟩ := ih (by omega) t ht
    let F := (univ : Finset (Finset (Fin d))).filter fun J => J.card = d - n
    obtain ⟨κ₂, _, t₂, hc₂, ht₂, hs₂, hF₂⟩ := symmetrise_level o W hT hTs hTc w (d - n) F
      (fun I hI => (mem_filter.1 hI).2) t₁ ht₁ (fun J hJ => hs₁ J (by omega))
    refine ⟨κ₂, inferInstance, t₂, ?_, ht₂, fun J hJ => ?_⟩
    · calc Fintype.card κ₂ + 1 ≤ (Fintype.card κ + 1) ^ (3 ^ F.card) := hc₂
        _ ≤ ((Fintype.card ι + 1) ^
              (3 ^ (univ.filter fun J : Finset (Fin d) => d + 1 - n ≤ J.card).card)) ^
              (3 ^ F.card) := Nat.pow_le_pow_left hc₁ _
        _ = (Fintype.card ι + 1) ^
              (3 ^ ((univ.filter fun J : Finset (Fin d) => d + 1 - n ≤ J.card).card +
                F.card)) := by rw [← pow_mul, pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by omega)
              (Nat.pow_le_pow_right (by norm_num) (card_filter_add_card_filter_le n (by omega)))
    · by_cases hJs : J.card = d - n
      · exact hF₂ J (mem_filter.2 ⟨mem_univ _, hJs⟩)
      · exact hs₂ J (by omega)

theorem symmetrise_all_blocks (o : Option ℕ) (W : Set V) {T : (Fin d → V) → K}
    (hT : IsMultilinearOn univ T) (hTs : IsSymmetricOn univ T) (hTc : InClass o univ T)
    (w : ℕ) {ι : Type} [Fintype ι] (t : ι → Term K V d) (ht : IsExpansion W T w t) :
    ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
      Fintype.card κ + 1 ≤ (Fintype.card ι + 1) ^ (3 ^ (2 ^ d)) ∧
      IsExpansion W T w t' ∧ ∀ J : Finset (Fin d), HasSymmetricFactor o t' J := by
  obtain ⟨κ, _, t', hc, ht', hs⟩ := symmetrise_blocks_card o W hT hTs hTc w (d + 1) le_rfl t ht
  refine ⟨κ, inferInstance, t', hc.trans (Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right (by norm_num) ?_)), ht', fun J => hs J (by omega)⟩
  calc (univ.filter fun J : Finset (Fin d) => d + 1 - (d + 1) ≤ J.card).card
      ≤ (univ : Finset (Finset (Fin d))).card := card_filter_le _ _
    _ = 2 ^ d := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]

end

def compositionWeight (d : ℕ) (c : Composition d) : ℕ := (c.blocks.map fun k => (d + 1) ^ k).sum

noncomputable def partitionWeights (d : ℕ) : Finset ℕ :=
  (univ.filter fun c : Composition d => 2 ≤ c.length).image (compositionWeight d)

theorem card_partitionWeights_add_one_le (d : ℕ) : (partitionWeights d).card + 1 ≤ 2 ^ (d - 1) := by
  have hex : ∃ c : Composition d, c.length < 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨Composition.ones 0, by simp⟩
    · exact ⟨Composition.single d hd, by simp⟩
  obtain ⟨c₀, hc₀⟩ := hex
  have hlt : (univ.filter fun c : Composition d => 2 ≤ c.length).card <
      (univ : Finset (Composition d)).card :=
    card_lt_card (filter_ssubset.2 ⟨c₀, mem_univ _, by omega⟩)
  rw [card_univ, composition_card] at hlt
  exact (Nat.succ_le_of_lt (lt_of_le_of_lt card_image_le hlt))

theorem weight_mem_partitionWeights {d : ℕ} {P : Finset (Finset (Fin d))}
    (hP : IsPartition univ P) (h2 : 2 ≤ P.card) : weight P ∈ partitionWeights d := by
  let c : Composition d :=
    { blocks := P.toList.map Finset.card
      blocks_pos := fun {i} hi => by
        obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hi
        exact (hP.nonempty B (mem_toList.1 hB)).card_pos
      blocks_sum := by
        rw [sum_map_toList, hP.sum_card, card_univ, Fintype.card_fin] }
  refine mem_image.2 ⟨c, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
  · show 2 ≤ (P.toList.map Finset.card).length
    rw [List.length_map, length_toList]
    exact h2
  · show ((P.toList.map Finset.card).map fun k => (d + 1) ^ k).sum = weight P
    rw [List.map_map, sum_map_toList]
    rfl

noncomputable def weightCount (d w : ℕ) : ℕ := ((partitionWeights d).filter fun x => x ≤ w).card

theorem weightCount_succ_of_notMem {d w : ℕ} (h : w + 1 ∉ partitionWeights d) :
    weightCount d (w + 1) = weightCount d w := by
  unfold weightCount
  congr 1
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨hx, hxw⟩
    refine ⟨hx, ?_⟩
    by_contra hcon
    have hx' : x = w + 1 := by omega
    exact h (hx' ▸ hx)
  · rintro ⟨hx, hxw⟩
    exact ⟨hx, by omega⟩

theorem weightCount_succ_of_mem {d w : ℕ} (h : w + 1 ∈ partitionWeights d) :
    weightCount d (w + 1) = weightCount d w + 1 := by
  unfold weightCount
  have he : ((partitionWeights d).filter fun x => x ≤ w + 1) =
      insert (w + 1) ((partitionWeights d).filter fun x => x ≤ w) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hx, hxw⟩
      rcases Nat.lt_or_ge x (w + 1) with h' | h'
      · exact Or.inr ⟨hx, by omega⟩
      · exact Or.inl (by omega)
    · rintro (rfl | ⟨hx, hxw⟩)
      · exact ⟨h, le_rfl⟩
      · exact ⟨hx, by omega⟩
  rw [he, card_insert_of_notMem]
  simp

theorem weightCount_add_one_le (d w : ℕ) : weightCount d w + 1 ≤ 2 ^ (d - 1) :=
  (Nat.add_le_add_right (card_filter_le _ _) 1).trans (card_partitionWeights_add_one_le d)

end B0169
