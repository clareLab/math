module

public import B0058.Homogeneity.Main
public import B0058.Statements.Main

public section

namespace B0058

universe u

theorem R0122 : Statements.WeaklyHomogeneousNilspaces.{u} :=
  weaklyHomogeneousNilspaces

theorem R0123 : Statements.HomogeneousStepNilspaces.{u} :=
  homogeneousStepNilspaces

#print axioms R0122
#print axioms R0123

end B0058
