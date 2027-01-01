module

public import B0199.Moment.Cube.LabelConditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

def MissingCornerConditional : Prop :=
  Local.TameGeneratorP → Local.SectionFamiliesP → Arith.EnlargedSetSpec → Arith.CocycleCountP →
    Arith.CharacterFibres → Main.LowLatticesSpec → Main.ZetaSpec → Main.LowColumnsSpec →
    Algebra.BoxDivisibilityCore → Algebra.DefectDivisibility → MissingCornerClosureP

end B0199.Moment.Cube
