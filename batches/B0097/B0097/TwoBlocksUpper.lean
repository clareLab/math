module

public import B0097.Counting
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0097

open Finset Statements

theorem fin_two_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by
  decide

theorem pairwise_disjoint_two {α : Type} {A : Fin 2 → Finset α} (hA : Disjoint (A 0) (A 1)) :
    Pairwise fun i j => Disjoint (A i) (A j) := by
  intro i j hij
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
  · exact absurd rfl hij
  · exact hA
  · exact hA.symm
  · exact absurd rfl hij

variable {α : Type} [DecidableEq α]

theorem subset_ground {k : ℕ} (A : Fin k → Finset α) (B : Finset α) (i : Fin k) :
    A i ⊆ Ground A B := fun _ hx =>
  mem_union_left _ (mem_biUnion.2 ⟨i, mem_univ _, hx⟩)

theorem card_ground_two {A : Fin 2 → Finset α} {B : Finset α} (hA : Disjoint (A 0) (A 1))
    (hB : ∀ i, Disjoint (A i) B) :
    (Ground A B).card = (A 0).card + (A 1).card + B.card := by
  unfold Ground
  rw [card_union_of_disjoint ((disjoint_biUnion_left _ _ _).2 fun i _ => hB i),
    card_biUnion fun _ _ _ _ h => pairwise_disjoint_two hA h, Fin.sum_univ_two]

theorem not_meets_iff {A : Fin 2 → Finset α} {B S : Finset α} (hA : Disjoint (A 0) (A 1))
    (hB : ∀ i, Disjoint (A i) B) (hS : S ⊆ Ground A B) :
    ¬ Meets A B S ↔ S ⊆ A 0 ∨ S ⊆ A 1 := by
  constructor
  · intro hH
    have hSB : ¬ (S ∩ B).Nonempty := fun h => hH (Or.inl h)
    have mem : ∀ x ∈ S, x ∈ A 0 ∨ x ∈ A 1 ∨ x ∈ B := by
      intro x hx
      have h := hS hx
      simp only [Ground, mem_union, mem_biUnion, mem_univ, true_and] at h
      rcases h with ⟨i, hi⟩ | hb
      · rcases fin_two_cases i with rfl | rfl
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hb)
    by_cases h₀ : (S ∩ A 0).Nonempty
    · have h₁ : ¬ (S ∩ A 1).Nonempty := fun h₁ => hH (Or.inr fun i => by
        rcases fin_two_cases i with rfl | rfl
        · exact h₀
        · exact h₁)
      left
      intro x hx
      rcases mem x hx with h | h | h
      · exact h
      · exact absurd ⟨x, mem_inter.2 ⟨hx, h⟩⟩ h₁
      · exact absurd ⟨x, mem_inter.2 ⟨hx, h⟩⟩ hSB
    · right
      intro x hx
      rcases mem x hx with h | h | h
      · exact absurd ⟨x, mem_inter.2 ⟨hx, h⟩⟩ h₀
      · exact h
      · exact absurd ⟨x, mem_inter.2 ⟨hx, h⟩⟩ hSB
  · rintro (h | h) (⟨x, hx⟩ | hall)
    · rw [mem_inter] at hx
      exact disjoint_left.1 (hB 0) (h hx.1) hx.2
    · obtain ⟨x, hx⟩ := hall 1
      rw [mem_inter] at hx
      exact disjoint_left.1 hA (h hx.1) hx.2
    · rw [mem_inter] at hx
      exact disjoint_left.1 (hB 1) (h hx.1) hx.2
    · obtain ⟨x, hx⟩ := hall 0
      rw [mem_inter] at hx
      exact disjoint_left.1 hA hx.2 (h hx.1)

theorem card_meets_add {A : Fin 2 → Finset α} {B : Finset α} [DecidablePred (Meets A B)]
    (hA : Disjoint (A 0) (A 1)) (hB : ∀ i, Disjoint (A i) B) {j : ℕ} (hj : 1 ≤ j) :
    (((Ground A B).powersetCard j).filter (Meets A B)).card + (A 0).card.choose j +
      (A 1).card.choose j = (Ground A B).card.choose j := by
  have e : ((Ground A B).powersetCard j).filter (fun S => ¬ Meets A B S) =
      (A 0).powersetCard j ∪ (A 1).powersetCard j := by
    ext S
    simp only [mem_filter, mem_union, mem_powersetCard]
    constructor
    · rintro ⟨⟨hS, hc⟩, hH⟩
      rcases (not_meets_iff hA hB hS).1 hH with h | h
      · exact Or.inl ⟨h, hc⟩
      · exact Or.inr ⟨h, hc⟩
    · rintro (⟨h, hc⟩ | ⟨h, hc⟩)
      · have hS := h.trans (subset_ground A B 0)
        exact ⟨⟨hS, hc⟩, (not_meets_iff hA hB hS).2 (Or.inl h)⟩
      · have hS := h.trans (subset_ground A B 1)
        exact ⟨⟨hS, hc⟩, (not_meets_iff hA hB hS).2 (Or.inr h)⟩
  have d : Disjoint ((A 0).powersetCard j) ((A 1).powersetCard j) := by
    refine disjoint_left.2 fun S h₀ h₁ => ?_
    rw [mem_powersetCard] at h₀ h₁
    have h := subset_inter h₀.1 h₁.1
    rw [disjoint_iff_inter_eq_empty.1 hA, subset_empty] at h
    rw [h, card_empty] at h₀
    omega
  have := card_filter_add_card_filter_not (s := (Ground A B).powersetCard j) (Meets A B)
  rw [e, card_union_of_disjoint d, card_powersetCard, card_powersetCard, card_powersetCard] at this
  omega

theorem no_partition {A : Fin 2 → Finset α} {B : Finset α} (hA : Disjoint (A 0) (A 1))
    (hB : ∀ i, Disjoint (A i) B) (h : ℕ)
    (hC : ((A 0).card + (A 1).card + B.card).choose 3 + B.card * (h + 1).choose 2 +
        h * ((A 0).card.choose 2 + (A 1).card.choose 2) <
      (A 0).card.choose 3 + (A 1).card.choose 3 +
        h * ((A 0).card + (A 1).card + B.card).choose 2)
    (P : Finset (Finset α × Finset α)) : ¬ Partitions (Meets A B) (Ground A B) (h + 2) P := by
  classical
  intro hP
  have h₀ : ¬ Meets A B ∅ := by
    rintro (⟨x, hx⟩ | hall)
    · simp at hx
    · obtain ⟨x, hx⟩ := hall 0
      simp at hx
  have key := partition_count_le (by omega) h₀ hP
  have e₁ := card_meets_add hA hB (j := 1) le_rfl
  have e₂ := card_meets_add hA hB (j := 2) (by omega)
  have e₃ := card_meets_add hA hB (j := 3) (by omega)
  rw [card_ground_two hA hB] at e₁ e₂ e₃
  simp only [Nat.choose_one_right] at e₁
  rw [show h + 2 - 2 = h by omega, show h + 2 - 1 = h + 1 by omega,
    show (((Ground A B).powersetCard 1).filter (Meets A B)).card = B.card by omega] at key
  rw [← e₂, ← e₃] at hC
  nlinarith

end B0097
