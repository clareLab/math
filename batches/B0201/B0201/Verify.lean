module

public import B0201.Main
public import B0201.Statements.Main

public section

namespace B0201

theorem R0549 : Statements.CopyCouplingBound :=
  stabilized_copy_coupling_bound

theorem R0550 : Statements.MeetingComponentDualBounds :=
  meeting_component_dual_bounds

theorem R0551 : Statements.DisjointRowsColumns :=
  disjoint_rows_columns

theorem R0552 : Statements.CopyBoundExamples :=
  copy_bound_examples

#print axioms R0549
#print axioms R0550
#print axioms R0551
#print axioms R0552

end B0201
