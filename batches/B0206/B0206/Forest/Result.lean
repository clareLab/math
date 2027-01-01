module

public import B0206.Forest.Final

@[expose] public section

namespace B0206.Forest

theorem finiteSetForests : Auxiliary.ForestFinal := by
  intro hE 𝔤 _ _ _ σ h2
  obtain ⟨P, hP⟩ := hE 𝔤 σ h2
  exact ⟨variationBound P, variationBound_pos hP, exists_forest h2 hP⟩

end B0206.Forest
