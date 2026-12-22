module

public import B0010.Agree
public import B0010.Collapse
public import B0010.Encoding
public import B0010.Encoding.Defs
public import B0010.FlowSections
public import B0010.FlowVars
public import B0010.FlowVars.Defs
public import B0010.Flows
public import B0010.Graph.Defs
public import B0010.Graph.Exists
public import B0010.Lift
public import B0010.LowerBound
public import B0010.Main
public import B0010.Procedure
public import B0010.Relative
public import B0010.SectionFamily
public import B0010.Statements.Basic
public import B0010.Statements.Main
public import B0010.Upper.Local
public import B0010.Upper.Steps
public import B0010.UpperBound

public section

namespace B0010

theorem R0034 : Statements.SynchronousRoundsAgree :=
  B0010.synchronousRoundsAgree

#print axioms R0034

theorem R0035 : Statements.RoundHierarchyWithCollapse :=
  B0010.roundHierarchyWithCollapse

#print axioms R0035

end B0010
