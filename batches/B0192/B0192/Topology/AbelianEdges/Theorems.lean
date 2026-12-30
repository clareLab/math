module

public import B0192.Topology.CirclePieces

public section

namespace B0192

universe u v

theorem residuallyFreeCombination : ResiduallyFreeCombination.{u} :=
  fun _ _ T => T.locallyIndicable_of_abelian_edges

theorem directProductVertexEmbedding : DirectProductVertexEmbedding.{u} :=
  fun _ _ T => T.hereditarily_embeddable_of_abelian_edges

theorem residuallyFreeDescent : ResiduallyFreeDescent.{u} :=
  fun _ _ _ _ T N _ _ => T.linnell_of_abelian_edges N

theorem separatingEmbedding : SeparatingEmbedding.{u} :=
  fun _ _ h _ _ => separating_abelian_intersection h

theorem nonseparatingEmbedding : NonseparatingEmbedding.{u, v} :=
  fun _ _ h _ _ h₁ h₂ h₃ h₄ _ _ _ => nonseparating_abelian_intersection h h₁ h₂ h₃ h₄



end B0192
