module

public import B0097.Main
public import B0097.TwoBlocksUpper

@[expose] public section

namespace B0097

open Finset Statements

variable {α : Type} [DecidableEq α]

theorem nonempty_split_two (A : Fin 2 → Finset α) (B : Finset α)
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (hB : ∀ i, Disjoint (A i) B) (j k : Fin 2)
    (hjk : j.succAbove 0 = k) (q : ℕ) (h₀ : q ≤ (A k).card + (B.card + 1) / 2)
    (h₁ : q - ((A j).card + 1) / 2 ≤ ((A k).card + B.card + 1) / 2) :
    Nonempty (IntervalPartition (fun S => S ⊆ Ground A B ∧ Meets A B S) q) := by
  refine nonempty_of_split A B j hA hB q (fun _ => ?_) fun _ => ?_
  · simp only [card_biUnion_succAbove hA j, Fin.sum_univ_one, hjk]
    exact h₀
  · obtain ⟨C⟩ := nonempty_one_block (fun i => A (j.succAbove i)) B (hB _)
    refine ⟨C.mono ?_⟩
    simp only [hjk]
    exact h₁

theorem nonempty_two_blocks {A : Fin 2 → Finset α} {B : Finset α} (hA : Disjoint (A 0) (A 1))
    (hB : ∀ i, Disjoint (A i) B)
    (hE : ((A 0).card + (A 1).card + B.card) % 2 = 1 ∨
      (min (A 0).card (A 1).card % 2 = 1 ∧ (A 0).card ≠ (A 1).card)) :
    Nonempty (IntervalPartition (fun S => S ⊆ Ground A B ∧ Meets A B S)
      (((A 0).card + (A 1).card + B.card) / 2 + 1)) := by
  have hA' := pairwise_disjoint_two hA
  by_cases hn : ((A 0).card + (A 1).card + B.card) % 2 = 1
  · obtain ⟨C⟩ := half_total 2 A B hA' hB
    exact ⟨C.mono (by rw [Fin.sum_univ_two]; omega)⟩
  · obtain ⟨hodd, hne⟩ := hE.resolve_left hn
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact nonempty_split_two A B hA' hB 0 1 (by decide) _ (by omega) (by omega)
    · exact nonempty_split_two A B hA' hB 1 0 (by decide) _ (by omega) (by omega)

end B0097
