module

public import B0199.Moment.Main.FirstMomentAssembly
public import B0199.Moment.Main.OffMatchingLimit

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0199.Moment

def CellRectangleConditional : Prop :=
  Arith.GaloisRectangleP → Arith.GridDecompositionP → Arith.EnlargedSetSpec →
    Arith.LocalCocycleFiniteness → Local.TameGeneratorP → Local.SectionFamiliesP →
    Means.RowCharactersP → CellRectangleP

theorem firstMomentConditional_of_cellRectangle (hcr : CellRectangleConditional) :
    FirstMomentConditional :=
  fun hwsc hfib hrect hdet hsm hgrid hbig hsel hcount hloc htg hcup htce hsec hrow haff hltc
    hmo hop =>
    firstMomentConditional_of_offMatchingOn
      (offMatchingOn_of_cellRectangle hcount hbig
        (hcr hrect hgrid hbig hloc htg hsec hrow))
      hwsc hfib hrect hdet hsm hgrid hbig hsel hcount hloc htg hcup htce hsec hrow haff hltc
      hmo hop

end B0199.Moment.Main
