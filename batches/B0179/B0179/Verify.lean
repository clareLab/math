module

public import B0179.Computability.Validity
public import B0179.Machine.Witness
public import B0179.Statements.Main

public section

namespace B0179

universe u

theorem R0458 : Statements.RegularValidityUndecidable.{u} :=
  RankProfile.undecidable_of_optimalRatio Machine.regularOptimalRatio

theorem R0459 : Statements.RegularOptimalRatio.{u} := by
  constructor
  · intro α ha hs
    obtain ⟨N, a, b, hg, he⟩ := Machine.regularOptimalRatio.{u} α ha hs
    exact ⟨N, a, b, hg, he, by rw [B0177.regularRankProfiles.{u} N]; exact he⟩
  · intro p q hq
    exact ⟨RankProfile.rational_optimalRatio p q hq, fun _ h => RankProfile.OptimalRatioAt.pos h⟩

#print axioms R0458
#print axioms R0459

end B0179
