module

public import B0137.Statements.Main
public import B0046.Rank

@[expose] public section

namespace B0137

open B0046

variable {n : ℕ}

theorem momentVectors_eq (k : ℕ) (S : Family n) :
    momentVectors k S = (fun y A => (y A : ℚ)) '' momentSet k S := by
  ext y
  constructor
  · rintro ⟨r, hs, hc, hy⟩
    exact ⟨moment k r, ⟨r, compatible_of_inter hc, hs, rfl⟩, funext fun A => (hy A).symm⟩
  · rintro ⟨_, ⟨r, hc, hs, rfl⟩, rfl⟩
    exact ⟨r, hs, inter_of_compatible hc, fun _ => rfl⟩

theorem momentRank_eq (k : ℕ) (S : Family n) :
    momentRank k S = Module.finrank ℚ (momentSpan k S) := by
  rw [momentRank, momentVectors_eq, momentSpan]

theorem momentRank_le (k : ℕ) (S : Family n) :
    momentRank k S ≤ ∑ j ∈ Finset.range k, n.choose j := by
  rw [momentRank_eq]
  exact finrank_momentSpan_le k S

end B0137
