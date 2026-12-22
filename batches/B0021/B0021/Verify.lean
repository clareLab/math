module

public import B0021.Bounds.Slice
public import B0021.Bounds.Upper
public import B0021.Main
public import B0021.Multisets.Identity
public import B0021.Multisets.Pair
public import B0021.Slice.Basic
public import B0021.Statements.Basic
public import B0021.Statements.Main
public import B0021.Tensor.DirectSum
public import B0021.Tensor.FamilyGrouped
public import B0021.Tensor.Flatten
public import B0021.Tensor.Grouping
public import B0021.Tensor.PowerForm
public import B0021.Tensor.Restrict
public import B0021.Tensor.RowPerm
public import B0021.Tensor.Rows
public import B0021.Tensor.ThreeTwo

public section

namespace B0021

universe u

theorem R0059 : Statements.RateBounds.{u} :=
  B0021.rateBounds

#print axioms R0059

theorem R0060 : Statements.RateLimit.{u} :=
  B0021.rateLimit

#print axioms R0060

end B0021
