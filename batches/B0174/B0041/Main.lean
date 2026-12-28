module

public import B0041.Cover.Final
public import B0041.Lower.Bound
public import B0041.Statements.Main

@[expose] public section

namespace B0041

open Statements

theorem stability_upper : ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)),
    ∃ t : Fin d → Equiv.Perm (Fin n), PairwiseCommuting t ∧
      changeCount s t ^ d ≤ C * n ^ (d - 1) * defectCount s := by
  intro d hd
  have : NeZero d := ⟨by omega⟩
  refine ⟨cD d, fun n s => ?_⟩
  obtain ⟨σ, hσ, hle⟩ := exists_commuting_changeCount_pow_le hd s
  rw [Fintype.card_fin] at hle
  exact ⟨σ, hσ, hle⟩

theorem almost_commuting_permutations : AlmostCommutingPermutations :=
  ⟨stability_upper, stability_lower⟩

end B0041
