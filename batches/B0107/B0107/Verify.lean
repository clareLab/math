module

public import B0107.CodeLowerBound
public import B0107.DimensionThree
public import B0107.LinearCodes
public import B0107.QuadraticCode
public import B0107.Statements.Main

public section

universe u

namespace B0107

theorem R0248 : Statements.QuadraticBroadcast :=
  quadratic_broadcast

theorem R0249 : Statements.OneCopyLowerBound.{u} :=
  ⟨general_lower_bound, linear_broadcast_dimension_three⟩

theorem R0250 : Statements.LinearLengthBounds.{u} :=
  ⟨linear_lower_bound, linear_upper_bound⟩

#print axioms R0248
#print axioms R0249
#print axioms R0250

end B0107
