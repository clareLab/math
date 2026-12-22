module

public import B0012.AddressGame
public import B0012.AddressIndex
public import B0012.AddressLower
public import B0012.AddressMatrix
public import B0012.AddressWidth3
public import B0012.Core
public import B0012.Cubic
public import B0012.Obstruction
public import B0012.Failed
public import B0012.Game
public import B0012.Kernel
public import B0012.Layers
public import B0012.OrBound
public import B0012.Outer
public import B0012.Pack
public import B0012.OutsideVars
public import B0012.Irredundant
public import B0012.Sharp
public import B0012.Statements.Basic

public section

namespace B0012

theorem R0037 : Statements.SmallCores :=
  small_cores

#print axioms R0037

theorem R0038 : Statements.PolyKernel :=
  Kernel.poly_kernel

#print axioms R0038

theorem R0039 : Statements.FailedMoves :=
  failed_moves

#print axioms R0039

theorem R0040 : Statements.OrEncoding :=
  or_encoding

#print axioms R0040

end B0012
