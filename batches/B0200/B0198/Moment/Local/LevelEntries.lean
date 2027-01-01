module

public import B0198.Moment.Local.UnramifiedEntry

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

theorem level_structures : LevelStructures := by
  intro D d k hk
  have hT := lowDatum_stable d
  exact ⟨⟨levelRefinement hT (by omega), fun s t => rfl, fun s => rfl⟩,
    fun a₀ η g => ⟨levelMap hT a₀ (fun i => η i g) g, fun t => rfl⟩⟩

end B0198.Moment.Local
