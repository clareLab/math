module

public import B0192.Applications.ChainDependence
public import B0192.Complex.FiniteRelations.Theorems
public import B0192.Complex.Power.Theorems
public import B0192.Criteria.Complex.FlatDimension
public import B0192.Criteria.Complex.FlatResolution
public import B0192.Criteria.LocalDescent.Theorems
public import B0192.Criteria.Powers.Theorems
public import B0192.CrossedProduct.SubgroupCoherence
public import B0192.CrossedProduct.VirtualFreeness
public import B0192.Descent.Span
public import B0192.GraphRing.Combination
public import B0192.GraphRing.Lewin
public import B0192.GraphRing.Relators.Theorems
public import B0192.LocallyIndicable.LocallyCyclic

public section

namespace B0192

universe u v

theorem treeCombination : TreeCombination.{u} :=
  ⟨graphCombination, groupCombination, hereditaryGroupCombination⟩

theorem locallyCyclicEdgeCombination : LocallyCyclicEdgeCombination.{u} := by
  intro G _ T he
  exact ⟨fun hv => locallyCyclicCombination G T hv he, fun hv => lewinCombination G T hv he⟩

theorem oneRelatorProducts : OneRelatorProducts.{u} := by
  intro A B _ _ w hl hr hp
  exact ⟨fun ha hb => oneRelatorProductSubgroups A B w ha hb hl hr hp,
    fun ha hb => oneRelatorProductEmbedding A B w ha hb hl hr hp,
    fun ha hb => poweredProductSubgroups A B w ha hb hl hr hp⟩

theorem reducibleComplexes : ReducibleComplexes.{u} := by
  refine ⟨infiniteComplexEmbedding, ?_, poweredProductCoherence⟩
  intro X _ h hn x H k _
  obtain ⟨D, _, φ, hi, he, hl, -⟩ := complexFlatDimension X h hn x H k
  let A := X.loops Set.univ x
  exact ⟨complexCoherence X h hn x H k, ⟨D, inferInstance, φ, hi, he, hl⟩,
    fun _ _ ψ hψ hc hm => X.flatDimension_of_linnell h hn (A.subtype.comp H.subtype)
      (A.subtype_injective.comp H.subtype_injective) ψ hψ hc hm⟩

theorem oneRelatorGroups : OneRelatorGroups.{u} := by
  intro ι r
  refine ⟨oneRelatorEmbedding ι r, fun H k _ => ?_⟩
  exact isCoherent_groupAlgebra_of_left k
    (isLeftCoherent_groupAlgebra_subgroup H (oneRelatorCoherence ι k r).1)

theorem linnellTreeDescent : LinnellTreeDescent.{u} := by
  intro G K _ _ T X hg
  obtain ⟨h₁, h₂⟩ := localGraphDescent G K T X hg
  refine ⟨h₁, fun i hi => ?_⟩
  obtain ⟨hs, hu, hU⟩ := h₂ i hi
  refine ⟨hs, hu, fun U hU' => ?_⟩
  obtain ⟨hl, hr⟩ := hU U hU'
  refine ⟨hl, hr, fun N ι _ s hc hd => ?_⟩
  exact CrossedProduct.linnellTransversalBasis G K X ⊤ N _ le_top hl ι
    (fun a => ⟨s a, Subgroup.mem_top _⟩) (fun g => hc g) hd

end B0192
