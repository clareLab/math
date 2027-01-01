module

public import B0202.Approximations
public import B0202.Representations
public import B0202.Optimality
public import B0202.Tuples

public section

namespace B0202

theorem R0553 : Statements.SharpProjectionImprovement :=
  ⟨gapPairImprovement, kazhdanPairImprovement, representationImprovement, optimalConstant⟩

theorem R0554 : Statements.TupleImprovement :=
  tupleImprovement

#print axioms R0553
#print axioms R0554

end B0202
