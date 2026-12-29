module

public import B0186.Statements.Main
public import B0186.DirectProduct
public import B0186.Sharpness
public import B0186.Bipartite

public section

namespace B0186

universe u

theorem R0486 : Statements.ArtinGroupRankStability.{u} :=
  ⟨rank_classification, quantitative_classification⟩

theorem R0487 : Statements.GraphRankStability.{u} :=
  ⟨graph_presentation_criterion, matching_repair, incident_edges,
    fun _ _ _ _ _ ha hb hab => rational_examples ha hb hab⟩

theorem R0488 : Statements.FreeGroupDirectProducts.{u} :=
  ⟨direct_product_criterion, free_times_cyclic, free_cyclic_retract, free_cyclic_separation⟩

theorem R0489 : Statements.RetractRankStability.{u} :=
  ⟨retract_transfer, bounded_lifts, presentation_independence⟩

theorem R0490 : Statements.OptimalWordBound.{u} :=
  ⟨word_estimate, sharp_word_estimate⟩

#print axioms R0486
#print axioms R0487
#print axioms R0488
#print axioms R0489
#print axioms R0490

end B0186
