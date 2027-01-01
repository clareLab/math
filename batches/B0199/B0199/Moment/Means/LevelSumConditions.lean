module

public import B0199.Moment.Means.SumConditions
public import B0199.Moment.Cube.LabelConditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

def PhaseSumsConditional : Prop :=
  Arith.WeightedSupportCounts → Arith.CharacterFibres → Arith.CocycleCountP →
    Arith.GaloisRectangleP → Arith.SupportMomentsP → Arith.GridDecompositionP →
    Arith.EnlargedSetSpec → Arith.PrefixFieldBoundsP → Arith.LocalCocycleFiniteness →
    Local.TameGeneratorP → Local.CupReciprocityOdd → Local.TameCupErrorOdd →
    UnramifiedCupCoboundary →
    (∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) →
    Cube.StrictLabelFactsP → Cube.SeparatingSetSpec → Cube.MissingCornerClosureP →
    Cube.PrefixControlP → Cube.CubePhaseP →
    Main.LevelColumnsP → Main.FirstMomentBoundsP → Main.ZetaSpec → Main.RootSystemSpec →
    Main.MuLogSpec → Main.UniformiserSpec → Main.LowLatticesSpec → Main.LowColumnsSpec →
    Algebra.SeparatingElement → Algebra.PowerTruncation →
    PhaseSumsP

end B0199.Moment.Means
