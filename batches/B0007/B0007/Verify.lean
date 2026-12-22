module

public import B0007.Certificate
public import B0007.Layers
public import B0007.MinimalCore
public import B0007.OrBound
public import B0007.OuterBound
public import B0007.RankBound
public import B0007.Statements.Basic
public import B0007.TestFamily
public import B0007.TwoBlocks
public import B0007.Universal

public section

namespace B0007

theorem R0022 : Statements.FailedCylinder :=
  fun _ _ _ _ width bad => exists_falsifying_subcube width bad

#print axioms R0022

theorem R0023 : Statements.TwoBlocks :=
  fun V d N => two_blocks V d N

#print axioms R0023

theorem R0024 : Statements.OrBound :=
  fun _ _ Y _ width encodes => or_lower width Y encodes

#print axioms R0024

end B0007
