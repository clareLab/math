module

public import B0199.Moment.Cube.CornerConditions
public import B0199.Moment.Local.ControlConditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

def CubePhaseConditional : Prop :=
  Local.TameGeneratorP → Local.SectionFamiliesP → Arith.EnlargedSetSpec → Arith.CocycleCountP →
    Main.LowLatticesSpec → Main.ZetaSpec → Main.LowColumnsSpec → Algebra.BoxDivisibilityCore →
    Algebra.DefectDivisibility → Algebra.PrefixUniquenessAbstract →
    Algebra.OperatorCoefficients → Algebra.BooleanCoefficients → Algebra.BooleanExpansion →
    Algebra.CochainIdentity → Local.AdmissiblePhaseP → Local.LocalEntriesControlP → CubePhaseP

end B0199.Moment.Cube
