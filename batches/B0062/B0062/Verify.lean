module

public import B0062.Main
public import B0062.Statements.Main

public section

namespace B0062

universe u

theorem R0131 : Statements.LinearSoficNotSofic.{u} :=
  linearSoficNotSofic

theorem R0132 : Statements.LinearSoficNotSoficFiniteField.{u} :=
  linearSoficNotSoficFiniteField

#print axioms R0131
#print axioms R0132

end B0062
