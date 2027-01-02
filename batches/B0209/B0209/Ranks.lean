module

public import B0209.ProjectiveFamily
public import B0189.ApproximateRank.Ultraproduct

@[expose] public section

noncomputable section

namespace B0209

open B0189 B0189.Statements

theorem ranks_of_bounds {G : Graph} {x : ℝ} (h₁ : x ≤ complementTracialRank G)
    (h₂ : complementProjectiveRank G ≤ x) :
    complementTracialRank G = x ∧ complementApproximateProjectiveRank G = x ∧
      complementProjectiveRank G = x := by
  obtain ⟨-, hTA, hAP⟩ := approximateProjectiveRankBounds
  have a := hTA G
  have b := hAP G
  exact ⟨by linarith, by linarith, by linarith⟩

theorem magicSquareRanks (G : Graph) (h : IsMagicSquareGraph G) :
    complementTracialRank G = 241 ∧ complementApproximateProjectiveRank G = 241 ∧
      complementProjectiveRank G = 241 :=
  ranks_of_bounds (magic_tracial_lower h)
    (magic_projective_upper (isCloneGraph_of_isMagicSquareGraph h))

theorem seventeen_ranks : complementTracialRank seventeenGraph = 17 / 4 ∧
    complementApproximateProjectiveRank seventeenGraph = 17 / 4 ∧
    complementProjectiveRank seventeenGraph = 17 / 4 :=
  ranks_of_bounds seventeen_tracial_lower seventeen_projective_upper

end B0209
