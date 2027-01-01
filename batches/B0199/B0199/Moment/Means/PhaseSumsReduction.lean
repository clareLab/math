module

public import B0199.Moment.Cube.LabelConditions
public import B0199.Moment.Means.ShapeBound

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

theorem labelUniverseWeight_holds (hCF : Arith.CharacterFibres) (hcount : Arith.CocycleCountP)
    (hSM : Arith.SupportMomentsP) (hGD : Arith.GridDecompositionP) (hES : Arith.EnlargedSetSpec)
    (hLF : Arith.LocalCocycleFiniteness) (htame : Local.TameGeneratorP)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hfacts : Cube.StrictLabelFactsP) (hSS : Cube.SeparatingSetSpec) (hζ : Main.ZetaSpec)
    (hlat : Main.LowLatticesSpec) (hcol : Main.LowColumnsSpec) : LabelUniverseWeight :=
  labelUniverseWeight_of (shapeWeight_of hCF hcount hSM hGD hES htame hsec hfacts hζ hlat hcol)
    hlat hLF hSS htame hζ hCF hES hsec

theorem phaseSums_of_paddedMean (hCF : Arith.CharacterFibres) (hcount : Arith.CocycleCountP)
    (hSM : Arith.SupportMomentsP) (hGD : Arith.GridDecompositionP) (hES : Arith.EnlargedSetSpec)
    (hLF : Arith.LocalCocycleFiniteness) (htame : Local.TameGeneratorP)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hfacts : Cube.StrictLabelFactsP) (hSS : Cube.SeparatingSetSpec)
    (hFM : Main.FirstMomentBoundsP) (hζ : Main.ZetaSpec) (hlat : Main.LowLatticesSpec)
    (hcol : Main.LowColumnsSpec) (hPT : Algebra.PowerTruncation) (hmean : PaddedMeanBound) :
    PhaseSumsP :=
  phaseSums_of_boxDecomposition hFM hCF hES hmean
    (boxDecomposition_exists_of htame hES hsec hfacts hPT hCF hFM
      (labelUniverseWeight_holds hCF hcount hSM hGD hES hLF htame hsec hfacts hSS hζ hlat hcol))

end B0199.Moment.Means
