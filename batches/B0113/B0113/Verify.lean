module

public import B0113.Main
public import B0113.Statements.Main

public section

namespace B0113

theorem R0263 : Statements.RobustQueryCost :=
  Statements.robust_query_cost

theorem R0264 : Statements.TwoBatchCoordinates :=
  Statements.two_batch_coordinates

theorem R0265 : Statements.LeastCoordinatesForBatches :=
  Statements.least_coordinates_for_batches

theorem R0266 : Statements.ManyBatchCoordinates :=
  Statements.many_batch_coordinates

#print axioms R0263
#print axioms R0264
#print axioms R0265
#print axioms R0266

end B0113
