module

public import B0114.Main
public import B0114.Statements.Main

public section

namespace B0114

theorem R0267 : Statements.SignMatrixConflictRank :=
  conflictGraph_rank

theorem R0268 : Statements.InnerProductConflictGraph :=
  innerProductConflictGraph_bounds

theorem R0269 : Statements.FlagChainRank :=
  flagChain_rank

theorem R0270 : Statements.AffineAverageRank :=
  affine_average_rank

#print axioms R0267
#print axioms R0268
#print axioms R0269
#print axioms R0270

end B0114
