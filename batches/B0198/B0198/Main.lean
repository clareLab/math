module

public import B0198.Moment.Generating
public import B0198.Ranks.MinimalRank
public import B0198.Ranks.EllipticCurves
public import B0198.Ranks.Goldfeld
public import B0198.Criteria.ComplexMultiplication.Ranks

public section

namespace B0198

open Twists

theorem generating_classes : Statements.GeneratingClasses :=
  Moment.generatingClasses

theorem minimal_rank : Statements.MinimalRank :=
  minimalRank Moment.generatingClasses

theorem elliptic_minimal_rank : Statements.EllipticMinimalRank := by
  intro 𝒜 hE' F L _ _ _ _ _ E _ U hU
  refine ⟨fun hcm =>
    Criteria.complexMultiplicationRanksOfRealizations Moment.generatingClasses 𝒜 hE' F L E U hU hcm,
    fun hE => ⟨vanishes_of_density hU (vanishes_rank_sub_one Moment.generatingClasses hE E),
      fun hncm A hA hR => vanishes_of_density hU
        (vanishes_selmerCorank A Moment.generatingClasses hE.toSemisimpleAbelianHypotheses hA
          ?_)⟩⟩
  rcases (hE.ellipticEndomorphisms F L E A hA hR).1 with ⟨h, -⟩ | ⟨-, -, hcm⟩
  · exact h
  · exact absurd hcm hncm

theorem goldfeld_conjecture : Statements.GoldfeldConjecture :=
  goldfeldConjecture Moment.generatingClasses

end B0198
