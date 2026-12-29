module

public import B0182.Correspondence.FamilyApproximation

@[expose] public section

namespace B0182

theorem strongInverseFamilies_of_abramovBoundedExponent
    (ha : Statements.AbramovBoundedExponent) : Statements.StrongInverseFamilies := by
  intro m k _ hk ι G _ _ ht
  exact ⟨strongInverseFamilies_necessary m k hk G ht,
    fun h => strongInverse_of_primary_bounds G h ha hk ht⟩

end B0182
