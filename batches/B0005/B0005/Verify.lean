module

public import B0005.Basic
public import B0005.Bound
public import B0005.HittingSet
public import B0005.Kernel
public import B0005.Main
public import B0005.PrefixCover
public import B0005.Statements.Basic

public section

namespace B0005

theorem R0017 : Statements.NordstromRazborov :=
  B0005.card_varSet_le_pow

#print axioms R0017

theorem ExplicitBound_holds : Statements.ExplicitBound :=
  B0005.card_varSet_le

#print axioms ExplicitBound_holds

end B0005
