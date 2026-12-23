module

public import B0060.Main
public import B0060.Statements.Main

public section

namespace B0060

universe u

theorem R0126 : Statements.GadgetCharStatement.{u} := BI.gadgetCharStatement

theorem R0127 : Statements.TracialGadgetsStatement.{u} := tracialGadgetsStatement

theorem R0128 : Statements.CommGapStatement.{u} := commGapStatement

#print axioms R0126
#print axioms R0127
#print axioms R0128

end B0060
