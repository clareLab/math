module

public import B0198.Cohomology.RelativeReciprocity
public import B0198.Cohomology.RelativePhase
public import B0198.Cohomology.TwoPrimaryInjectivity
public import B0198.Cohomology.OddNormParity
public import B0198.Cohomology.OddTameQuotient

public section

namespace B0198.Cohomology

theorem numberFieldPhase : Statements.NumberFieldPhase := by
  intro K _ _ r hr
  have ht : TamePlaces (oddPlaces K) :=
    ⟨fun p hp => oddTameQuotient K p hp, fun _ hv => hv⟩
  have norm : QuadraticNormPrinciple := localGlobalEquivalence.mp twoPrimaryInjectivity
  obtain ⟨F, hf⟩ := ((relativeReciprocity K r hr _ ht).mpr ⟨norm, oddNormParity K⟩).2
  exact ⟨F, hf, fun P C => relativePhase _ _ _ r P C F⟩

end B0198.Cohomology
