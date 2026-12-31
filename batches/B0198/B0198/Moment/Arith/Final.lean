module

public import B0198.Moment.Arith.GridDecomposition
public import B0198.Moment.Arith.EnlargedSet
public import B0198.Moment.Arith.GaloisRectangle
public import B0198.Moment.Arith.SimultaneousDetection
public import B0198.Moment.Arith.RegularSupports
public import B0198.Moment.Arith.GaloisRectangleGeneral
public import B0198.Moment.Arith.PrefixFieldStructure
public import B0198.Moment.Arith.PrefixFieldDiscriminants
public import B0198.Moment.Arith.TwoPowerDiscriminants
public import B0198.Moment.Arith.EndpointMass

public section

namespace B0198.Moment.Arith

theorem prefixFieldBounds : PrefixFieldBounds :=
  prefixFieldBounds_of_twoPowerDiscriminantBound twoPowerDiscriminantBound

theorem sampleDensityBounds : SampleDensityBounds := by
  intro F _ _
  exact sample_card_bounds F

theorem sampleDensity : SampleDensity := by
  intro F _ _
  obtain ⟨c, C, hc, -, h⟩ := sample_card_bounds F
  exact ⟨c, hc, h.mono fun X hX => hX.1⟩

end B0198.Moment.Arith
