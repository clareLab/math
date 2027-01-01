module

public import B0198.RamifiedCharacters.Core.SupportOffMatchingLimit
public import B0198.RamifiedCharacters.Core.SupportReduction

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem fullCountMeans_of_rectangles
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hsec : Local.SectionFamilies) (hden : Arith.SampleDensity)
    (hrect : B0198.Moment.Arith.GaloisRectangleDyadic) (hrow : Means.RowCharacters)
    (hspec : B0198.Moment.Arith.IsEnlargedAll) : FullCountMeans :=
  fullCountMeans_of_supportOffMatching hfin hbig hsup hsec hden
    (supportOffMatchingSums_of_rectangles hrect hrow hspec hsec)

theorem firstMomentBoundsPaired_of_rectangles
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hdet : Arith.FrobeniusDetection) (hden : Arith.SampleDensity)
    (hrec : Local.BinaryCupReciprocity) (hsec : Local.SectionFamilies)
    (hrect : B0198.Moment.Arith.GaloisRectangleDyadic) (hrow : Means.RowCharacters)
    (hspec : B0198.Moment.Arith.IsEnlargedAll) (hreq : RequiredChoicesMass) :
    Main.FirstMomentBoundsPaired :=
  firstMomentBoundsPaired_of_supports hfin hbig hsup hdet hden hrec hsec
    (supportOffMatchingSums_of_rectangles hrect hrow hspec hsec) hreq

end B0198.Moment
