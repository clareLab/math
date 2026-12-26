module

public import B0139.Commutant.Matrix
public import B0139.Coupling.Main
public import B0139.Minors.Main
public import B0139.Polarization.Coding
public import B0139.Polarization.Outputs
public import B0139.Sofic.Main
public import B0139.Statements.Main

public section

namespace B0139

universe u v

theorem R0336 : Statements.CommutantRankStability :=
  commutantRankStability

theorem R0337 : Statements.UniformCouplingsNearPermutations :=
  ⟨uniformCouplingBitStrings, uniformCouplingAlphabets⟩

theorem R0338 : Statements.TriangularKroneckerOutputs.{u} :=
  triangularKroneckerOutputs

theorem R0339 : Statements.RandomFrozenSetsBitError.{u} :=
  randomFrozenSetsBitError

theorem R0340 : Statements.RankModelsManyMinorsAtGenerators.{u, v} :=
  ⟨nonSoficRankModelsManyMinors, elementaryGeneratorsManyMinors⟩

theorem R0341 : Statements.SoficIffDoublyStochasticKernelModels.{u} :=
  ⟨soficIffDoublyStochasticKernels, soficIffDoublyStochasticKernelsGenerators⟩

#print axioms R0336
#print axioms R0337
#print axioms R0338
#print axioms R0339
#print axioms R0340
#print axioms R0341

end B0139
