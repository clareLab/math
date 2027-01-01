module

public import B0199.Moment.Conditions
public import B0199.Moment.Means.Conditions
public import B0199.Moment.Local.PhaseConditions
public import B0199.Moment.Arith.EnlargedConditions
public import B0199.Moment.Algebra.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0199.Moment

def FirstMomentConditional : Prop :=
  Arith.WeightedSupportCounts → Arith.CharacterFibres → Arith.GaloisRectangleP →
    Arith.FrobeniusDetectionP → Arith.SupportMomentsP → Arith.GridDecompositionP →
    Arith.EnlargedSetSpec → Arith.SelmerRankBound → Arith.CocycleCountP →
    Arith.LocalCocycleFiniteness → Local.TameGeneratorP → Local.CupReciprocityOdd →
    Local.TameCupErrorOdd → Local.SectionFamiliesP → Means.RowCharactersP →
    Algebra.AffineLinearization → Algebra.LocalTameCondition → Algebra.MatchingOdd →
    Algebra.OperatorCoefficients → FirstMomentBoundsP

end B0199.Moment.Main
