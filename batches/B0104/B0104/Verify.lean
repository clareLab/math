module

public import B0104.Main
public import B0104.Statements.Main

public section

namespace B0104

theorem R0242 : Statements.SingularValueCoverage :=
  singularValueCoverage_holds

theorem R0243 : Statements.RectangleCoverage :=
  rectangleCoverage_holds

theorem R0244 : Statements.SupportRestrictedNPHard :=
  supportRestrictedNPHard_holds

#print axioms R0242
#print axioms R0243
#print axioms R0244

end B0104
