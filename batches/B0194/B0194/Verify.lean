module

public import B0194.Corollaries

public section

namespace B0194

universe u v w z

theorem R0525 : Statements.ClassTAtiyah.{u} := by
  refine ⟨?_, fun H Q _ _ h p e he =>
    ⟨h.rankDenominator_iff p he, fun ht => h.rankDenominator_ker_iff ht p he⟩⟩
  intro G _ hG d hd
  refine ⟨fun k => ⟨(strongAtiyahClassT G hG d hd k).1, (strongAtiyahClassT G hG d hd k).2, ?_⟩,
    GroupVonNeumannAlgebra.semisimpleClassT G hG d hd⟩
  rintro (hk | hk | hk)
  · exact centerValuedAtiyahClassT G hG d hd k hk
  · exact (complex_center_class_t G hG d hd).2 (Or.inl hk) k
  · exact (complex_center_class_t G hG d hd).2 (Or.inr hk) k

theorem R0526 : Statements.IndicableExtensionsAtiyah.{u} :=
  ⟨fun _ _ h => ⟨h.isTorsionFree, h.centerValuedAtiyah⟩,
    fun G _ T h => (indicable_tree_atiyah G T h).2.1,
    fun G _ h => ⟨(iteratedClassAtiyah G h).2, h.rank_properties.2.1, h.rank_properties.2.2⟩,
    fun G _ K _ hi hq => (quotientAtiyah G K hi.isTorsionFree hi hq).2,
    quotient_class_examples.{u}.1, quotient_class_examples.{u}.2.1,
    quotient_class_examples.{u}.2.2.1,
    quotient_class_examples.{u}.2.2.2.1, quotient_class_examples.{u}.2.2.2.2.2⟩

theorem R0527 : Statements.GraphClosureApproximation.{u, v, w, z} :=
  ⟨fun G _ hG k => (graphClassApproximation G hG).1 k, graph_class_transfer,
    fun G _ F _ I q X l h => ⟨fun hg => commuting_action_approximation G hg F I q X l h,
      fun H _ hh f => (relative_commuting_actions G H hh f).2 F I q X l h⟩,
    tracial_approximation⟩

theorem R0528 : Statements.RepresentationTwisting.{u} := by
  intro G _ d π h
  rcases h with ⟨T, hT⟩ | ⟨H, hH, hu | ht⟩ | ⟨K, hK, ht, hb | ⟨hi, hq⟩⟩ | h
  · exact vertex_twist G T d π hT
  · exact unitarizable_twist G d π H hH hu
  · exact transferTwist G d π (Or.inl ⟨H, hH, ht⟩)
  · exact transferTwist G d π (Or.inr (Or.inl ⟨K, hK, ht, Or.inl hb⟩))
  · exact transferTwist G d π (Or.inr (Or.inl ⟨K, hK, ht, Or.inr ⟨hi.isTorsionFree, hi, hq⟩⟩))
  · exact transferTwist G d π (Or.inr (Or.inr h))

theorem R0529 : Statements.AbelianImages.{u} :=
  abelian_images

theorem R0530 : Statements.AugmentationDomination.{u} :=
  ⟨fun _ _ _ _ _ _ _ _ h => h.exists_rank,
    fun k G D _ _ _ φ hl hf =>
      ⟨(invertible_model_criterion G k D φ (matrix_models k G D φ hl hf).1).1,
        (matrix_models k G D φ hl hf).2⟩,
    augmentation_quotients⟩

#print axioms R0525
#print axioms R0526
#print axioms R0527
#print axioms R0528
#print axioms R0529
#print axioms R0530

end B0194
