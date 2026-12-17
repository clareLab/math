module

public import B0005.Balance
public import B0005.Basic
public import B0005.Bound
public import B0005.Cut
public import B0005.Heads
public import B0005.Main
public import B0005.Statements.Basic

public section

namespace B0005

theorem R0017 : Statements.NordstromRazborov :=
  B0005.varSet_bound

#print axioms R0017

theorem ExplicitBound_holds : Statements.ExplicitBound :=
  B0005.varSet_explicit

#print axioms ExplicitBound_holds

end B0005
