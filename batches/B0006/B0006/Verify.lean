module

public import B0006.Derivable
public import B0006.Expansion
public import B0006.Extraction
public import B0006.Local
public import B0006.LocalFunctions
public import B0006.Partition
public import B0006.PathGrid
public import B0006.PathSinks
public import B0006.PebbleDerivation
public import B0006.Pebbling
public import B0006.Precise
public import B0006.Quadratic
public import B0006.Representatives
public import B0006.Resolve
public import B0006.Space
public import B0006.Statements.Basic
public import B0006.Statements.Gap
public import B0006.Statements.Pebbling
public import B0006.Statements.Resolution
public import B0006.Step
public import B0006.Strategy
public import B0006.Support
public import B0006.Time
public import B0006.TimeSpace
public import B0006.Transfer
public import B0006.Transition
public import B0006.Upper
public import B0006.Xor

public section

namespace B0006

theorem R0018 : Statements.XorBound :=
  xor_bound

#print axioms R0018

theorem R0019 : Statements.ResolutionTransfer :=
  resolution_transfer

#print axioms R0019

theorem R0020 : Statements.PebblingTransfer :=
  pebbling_transfer

#print axioms R0020

theorem R0021 : Statements.TimeSpaceGap :=
  time_space_gap

#print axioms R0021

end B0006
