module

public import B0116.Embedding.Theorem
public import B0116.SpecialLinear.Action
public import B0116.SpecialLinear.CoarseEmbedding
public import B0116.Statements.Main

public section

namespace B0116

theorem R0275 : Statements.ConditionalEntropyHadamardEmbedding :=
  conditionalEntropyHadamardEmbedding

theorem R0276 : Statements.SpecialLinearHeight :=
  specialLinearHeight

theorem R0277 : Statements.PartitionsNoCoarseHilbertEmbedding :=
  partitionsNoCoarseHilbertEmbedding

#print axioms R0275
#print axioms R0276
#print axioms R0277

end B0116
