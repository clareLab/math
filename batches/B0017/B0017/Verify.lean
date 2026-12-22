module

public import B0017.Balanced
public import B0017.BinaryDigits
public import B0017.BinaryImage
public import B0017.CarryEquiv
public import B0017.CharDvd
public import B0017.CharNotDvd
public import B0017.CondDimBounds
public import B0017.EightSubgroups
public import B0017.FanoModels
public import B0017.FanoPlane
public import B0017.Inclusion
public import B0017.IndexTwo
public import B0017.KernelSplit
public import B0017.Main
public import B0017.MissingPair
public import B0017.MixedCone
public import B0017.ModelCount
public import B0017.ModelLog
public import B0017.PlaneModel
public import B0017.ProjImages
public import B0017.Rank
public import B0017.RankFamily
public import B0017.RankFamilyBounds
public import B0017.RankInequality
public import B0017.Separation
public import B0017.SevenSubgroups
public import B0017.SixSubgroups
public import B0017.SortedTriples
public import B0017.Statements.Basic
public import B0017.Statements.Main
public import B0017.Subgroups
public import B0017.Toggle
public import B0017.Torsion
public import B0017.TorsionCount
public import B0017.Twist
public import B0017.Witness

public section

namespace B0017

theorem R0049 : Statements.AbelianEntropyEscapes :=
  B0017.abelianEntropyEscapes

#print axioms R0049

theorem R0050 : Statements.BalancedSeparation :=
  B0017.balancedSeparation

#print axioms R0050

theorem R0051 : Statements.RankInequalityFamily :=
  B0017.rankInequalityFamily

#print axioms R0051

theorem R0052 : Statements.EightThreshold :=
  B0017.eightThreshold

#print axioms R0052

theorem TorsionCount_holds : Statements.TorsionCount :=
  B0017.torsionCount

#print axioms TorsionCount_holds

theorem SixRecode_holds : Statements.SixRecode :=
  B0017.sixRecode

#print axioms SixRecode_holds

theorem CarryChart_holds : Statements.CarryChart :=
  B0017.carryChart

#print axioms CarryChart_holds

theorem IndexTwoSplit_holds : Statements.IndexTwoSplit :=
  B0017.indexTwoSplit

#print axioms IndexTwoSplit_holds

end B0017
