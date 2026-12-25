module

public import B0113.Basic

@[expose] public section

namespace B0113

open Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

theorem majority_robust {V : Finset Ω} {h r : ℕ} (hV : V.card = 2 * (h + r) + 1) :
    Robust (majority V (h + r)) h r := by
  intro S hS b
  refine ⟨fun _ => b, fun x hx => majority_eq (by omega) ?_⟩
  calc (V.filter fun i => x i ≠ b).card
      ≤ (S ∪ univ.filter fun i => i ∉ S ∧ x i ≠ b).card := by
        apply card_le_card
        intro i hi
        simp only [mem_filter] at hi
        by_cases hiS : i ∈ S
        · exact mem_union_left _ hiS
        · exact mem_union_right _ (by simp [hiS, hi.2])
    _ ≤ S.card + distOff S x (fun _ => b) := card_union_le _ _
    _ ≤ h + r := by omega

theorem nonadaptive_threshold (h r q : ℕ) :
    (∃ (U : Finset Ω) (f : Word Ω → Bool), U.card ≤ q ∧ DependsOn f U ∧ Robust f h r) ↔
      2 * (h + r) + 1 ≤ min q (Fintype.card Ω) := by
  constructor
  · rintro ⟨U, f, hU, hd, hrob⟩
    have := card_le_of_dependsOn hd hrob
    have := card_le_univ U
    omega
  · intro hq
    obtain ⟨V, -, hV⟩ := exists_subset_card_eq (s := (univ : Finset Ω))
      (n := 2 * (h + r) + 1) (by rw [card_univ]; omega)
    exact ⟨V, majority V (h + r), by omega, majority_dependsOn V _, majority_robust hV⟩

end B0113
