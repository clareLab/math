module

public import B0014.Anf
public import B0014.Approx
public import B0014.Boundaries
public import B0014.Completeness
public import B0014.Counting
public import B0014.Defs
public import B0014.Deletion
public import B0014.Downset
public import B0014.Expansion
public import B0014.Finite
public import B0014.Main
public import B0014.Monotone
public import B0014.NormalForm
public import B0014.RankBudget
public import B0014.Reduction
public import B0014.Statements.Basic
public import B0014.Statements.Main
public import B0014.Support
public import B0014.Trees

public section

namespace B0014

theorem R0045 : Statements.FixedWidthSeparation :=
  B0014.fixedWidthSeparation

#print axioms R0045

theorem R0046 : Statements.SharedProductsBound :=
  B0014.sharedProductsBound

#print axioms R0046

theorem RandomUnsatisfiable_holds : Statements.RandomUnsatisfiable :=
  B0014.randomUnsatisfiable

#print axioms RandomUnsatisfiable_holds

theorem LinearFactorsComplete_holds : Statements.LinearFactorsComplete :=
  B0014.linearFactorsComplete

#print axioms LinearFactorsComplete_holds

theorem WidthFactorsShort_holds : Statements.WidthFactorsShort :=
  B0014.widthFactorsShort

#print axioms WidthFactorsShort_holds

end B0014
