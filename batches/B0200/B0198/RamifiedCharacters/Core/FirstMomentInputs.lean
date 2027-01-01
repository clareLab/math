module

public import B0198.RamifiedCharacters.Core.RequiredChoices
public import B0198.RamifiedCharacters.Core.MissingSupportBound

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem requiredChoicesMass_of_rectangles
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hsec : Local.SectionFamilies) (hden : Arith.SampleDensity)
    (hrect : B0198.Moment.Arith.GaloisRectangleDyadic) (hrow : Means.RowCharacters)
    (hspec : B0198.Moment.Arith.IsEnlargedAll) : RequiredChoicesMass :=
  requiredChoicesMass_of_missing hfin hbig hsup hsec hden
    (missingOffMatchingSums_of_rectangles hrect hrow hspec hsec)

theorem firstMomentBoundsPaired_of_inputs
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hdet : Arith.FrobeniusDetection) (hden : Arith.SampleDensity)
    (hrec : Local.BinaryCupReciprocity) (hsec : Local.SectionFamilies)
    (hrect : B0198.Moment.Arith.GaloisRectangleDyadic) (hrow : Means.RowCharacters)
    (hspec : B0198.Moment.Arith.IsEnlargedAll) : Main.FirstMomentBoundsPaired :=
  firstMomentBoundsPaired_of_rectangles hfin hbig hsup hdet hden hrec hsec hrect hrow hspec
    (requiredChoicesMass_of_rectangles hfin hbig hsup hsec hden hrect hrow hspec)

theorem firstMomentBoundsPaired_of_parts
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hsup : Arith.SupportMoments) (hdet : Arith.FrobeniusDetection) (hden : Arith.SampleDensity)
    (hrec : Local.BinaryCupReciprocity) (hsec : Local.SectionFamilies)
    (hrect : B0198.Moment.Arith.GaloisRectangleDyadic) (hrow : Means.RowCharacters)
    (hspec : B0198.Moment.Arith.IsEnlargedAll) : Main.FirstMomentBoundsPaired :=
  firstMomentBoundsPaired_of_inputs hfin hspec hsup hdet hden hrec hsec hrect hrow hspec

end B0198.Moment
