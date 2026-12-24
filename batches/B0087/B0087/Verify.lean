module

public import B0087.EdgeQueries
public import B0087.SpanDimension
public import B0087.Statements.Main

public section

namespace B0087

theorem R0197 : Statements.SubsetQueriesOnClosedSets :=
  subsetQueriesOnClosedSets

theorem R0198 : Statements.SubsetQueriesWithForbiddenPositions :=
  subsetQueriesWithForbiddenPositions

theorem R0199 : Statements.EdgeQueriesWithForbiddenPositions :=
  edgeQueriesWithForbiddenPositions

#print axioms R0197
#print axioms R0198
#print axioms R0199

end B0087
