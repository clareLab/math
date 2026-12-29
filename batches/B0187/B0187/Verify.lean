module

public import B0187.Algebra.NonUnitalEmbedding
public import B0187.Algebra.SingleGenerator
public import B0187.Groups.CommonEmbedding
public import B0187.Groups.ConjugationLength
public import B0187.Rank.UniqueRank
public import B0187.Statements.Main

public section

namespace B0187

theorem R0491 : Statements.TwoGeneratedEnvelopes :=
  ⟨algebraEnvelope, ringEnvelope, twoGeneratorsOptimal⟩

theorem R0492 : Statements.NonUnitalAlgebras :=
  nonUnitalEmbedding

theorem R0493 : Statements.UniqueRankExtensions :=
  ⟨uniqueRankRing, uniqueRankAlgebra⟩

theorem R0494 : Statements.SimpleKazhdanGroups :=
  ⟨commonKazhdanGroup, conjugationConstants⟩

theorem R0495 : Statements.IsometricCommutators :=
  commonUnitGroup

#print axioms R0491
#print axioms R0492
#print axioms R0493
#print axioms R0494
#print axioms R0495

end B0187
