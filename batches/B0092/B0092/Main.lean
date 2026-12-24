module

public import B0092.Rigidity.Main
public import B0092.Orth.Main
public import B0092.Sofic.Heights
public import B0092.Sofic.Hyperlinear

@[expose] public section

namespace B0092

open Statements

universe u v

theorem sofic_rank_models : SoficRankModels.{u, v} := by
  intro G _
  obtain ⟨h1, h2⟩ := sofic_iff_few_minors.{u, v} G
  obtain ⟨h3, h4⟩ := sofic_iff_low_height.{u, v} G
  exact ⟨h1, h2, h3, h4⟩

theorem sofic_rational_orthogonal : SoficRationalOrthogonal.{u} := by
  intro G _
  obtain ⟨h1, h2⟩ := sofic_iff_rational_orthogonal G
  exact ⟨h1, h2, fun hyp F ε hε => orthogonal_models_of_isHyperlinear hyp F hε⟩

end B0092
