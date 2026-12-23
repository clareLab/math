module

public import B0061.MinorCount
public import B0061.RandomSubmatrix
public import B0061.Statements.Main

public section

namespace B0061

universe u

theorem R0129 : Statements.RandomSubmatrixRank.{u} :=
  random_submatrix_rank

theorem R0130 : Statements.KroneckerMinorCount.{u} :=
  kronecker_minor_count

#print axioms R0129
#print axioms R0130

end B0061
