module

public import B0104.Statements.Main
public import B0104.Rectangle
public import B0104.SingularValues
public import B0104.Hardness.Main

@[expose] public section

namespace B0104

open Statements

theorem singularValueCoverage_holds : SingularValueCoverage :=
  fun _ _ _ _ W k => singularValueCoverage W k

theorem rectangleCoverage_holds : RectangleCoverage :=
  fun _ _ _ _ _ _ A a ha r s D => rectangleCoverage A a ha r s D

end B0104
