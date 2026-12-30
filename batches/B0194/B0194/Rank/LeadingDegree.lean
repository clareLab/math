module

public import B0194.Rank.CharacterWindow
public import B0194.Rank.GradedRows

@[expose] public noncomputable section

namespace B0194

open scoped Classical

variable {G E D ι κ α : Type*} [Group G] [DivisionRing E] [DivisionRing D]
  [Fintype ι] [Fintype κ] (φ : MonoidAlgebra E G →+* D)
  {H : Subgroup G} (χ : H →* Multiplicative ℤ) (r : α → H)
  (T : Finset α) (A : α → Matrix ι κ E) (d : ℤ)
  (hd : ∀ g ∈ T, (χ (r g)).toAdd ≤ d)

include hd in
theorem characterWindow_leading_le (t : H) (ht : χ t = Multiplicative.ofAdd 1)
    (S U : Finset ℤ) :
    rowRank (characterWindow φ χ t ht r (T.filter fun g => (χ (r g)).toAdd = d) A S U) ≤
      rowRank (characterWindow φ χ t ht r T A S U) := by
  refine rowRank_le_of_leading_rows _ _ (fun p => p.2.val + d) (fun q => q.2.val) ?_ ?_
  · intro p q hp
    refine Finset.sum_eq_zero fun g hg => ite_eq_right ?_
    have := hd g hg
    omega
  · intro p q
    unfold characterWindow
    rw [Finset.sum_filter]
    split_ifs with h
    · refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : (χ (r g)).toAdd = d
      · rw [ite_eq_left hg]
      have h' : q.2.val ≠ p.2.val + (χ (r g)).toAdd := by omega
      simp [hg, h']
    · refine Finset.sum_eq_zero fun g _ => ?_
      by_cases hg : (χ (r g)).toAdd = d
      · simp [hg, Ne.symm h]
      · simp [hg]

include hd in
theorem rowRank_leading_degree_le (hf : IsHughesFree E G D φ)
    (hg : H.FG) (hc : Function.Surjective χ) :
    rowRank (characterMatrix φ r (T.filter fun g => (χ (r g)).toAdd = d) A) ≤
      rowRank (characterMatrix φ r T A) := by
  obtain ⟨t, ht⟩ := hc (Multiplicative.ofAdd 1)
  apply le_of_window_comparison
  intro δ hδ
  obtain ⟨S, U, hn, hu, hw⟩ := exists_character_window χ (T.image r) hδ
  have hs : ∀ g ∈ T, ∀ x ∈ S, x + (χ (r g)).toAdd ∈ U :=
    fun g h => hw _ (Finset.mem_image_of_mem r h)
  let V := T.filter fun g => (χ (r g)).toAdd = d
  have hl := (characterWindow_bounds φ χ t ht r V A S U
    (fun g h => hs g (Finset.mem_filter.mp h).1) hf hg hc).1
  have hr := (characterWindow_bounds φ χ t ht r T A S U hs hf hg hc).2
  exact ⟨_, _, hn.card_pos, hu,
    hl.trans ((characterWindow_leading_le φ χ r T A d hd t ht S U).trans hr)⟩

end B0194
