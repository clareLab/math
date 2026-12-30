module

public import B0194.Rank.AbelianImages
public import B0194.Rank.CommutingActions
public import B0194.Rank.TracialTransfer
public import B0194.Rank.UnitaryQuotient
public import B0194.Rank.MatrixModels

public import B0194.Rank.LaurentRank
public import B0194.Rank.LaurentUniqueness
public import B0194.Rank.CyclicAverage
public import B0194.Rank.CyclicIndependence
public import B0194.Rank.IntegralClosureRank
public import B0194.Rank.CyclicModel
public import B0194.Rank.CyclicRegular
public import B0194.Rank.DivisionEquivalence
public import B0194.Rank.CyclicDivisionRank
public import B0194.Rank.ModelUnits
public import B0194.Rank.SoficQuotient
public import B0194.Rank.ModelConvergence
public import B0194.Rank.ModelCriterion

public import B0194.Rank.QuotientBound
public import B0194.Rank.AmenableModels
public import B0194.Rank.ModelImage
public import B0194.Rank.OreRank
public import B0194.Rank.DivisionApproximation
public import B0194.Rank.OreHughesFree
public import B0194.Rank.AmenableImages
public import B0194.Rank.RegularTwist
public import B0194.Groups.SeparableImages
public import B0194.Rank.RegularRankLimit
public import B0194.Rank.FellAbsorption
public import B0194.Rank.FiniteEdges
public import B0194.Rank.Systems
public import B0194.Rank.Intersection
public import B0194.Rank.ProjectedSolutions
public import B0194.Rank.SelectionDescent
public import B0194.Rank.TreeSelection
public import B0194.Rank.SeparableEdges
public import B0194.Rank.FiniteSuborbits
public import B0194.Rank.IntegralCenter
public import B0194.Rank.FiniteGroup
public import B0194.Rank.FiniteStabilizerRanks
public import B0194.Rank.LcmBound
public import B0194.Rank.MarkedRankConvergence
public import B0194.Rank.RelativeMaximality
public import B0194.Rank.TreeMinimum
public import B0194.Rank.Twisting
public import B0194.Rank.VertexTwist
public import B0194.Lemmas
public import B0194.Rank.CoamenableEdges
public import B0194.Rank.VirtuallyIndicableVertices
public import B0194.Rank.FiniteEdgeRankGroup
public import B0194.Rank.ClassTCenter
public import B0194.Rank.IteratedTreeCenter
public import B0194.Rank.AugmentationQuotients
public import B0194.Rank.IndicableTree
public import B0194.Rank.LocalizationRank
public import B0194.Rank.MatrixDerivation
public import B0194.Rank.SubgroupCentralizer
public import B0194.Rank.IndicableTreeRanks
public import B0194.Rank.VirtualTreeRanks
public import B0194.Rank.VertexApproximation
public import B0194.Rank.FreeApproximation
public import B0194.Rank.CornerInverse
public import B0194.Rank.TriangularRealization
public import B0194.Rank.GraphClassTwist
public import B0194.Rank.RelativeImage
public import B0194.Groups.ProjectiveStabilizers
public import B0194.Rank.IteratedClass
public import B0194.Rank.IteratedRanks
public import B0194.Rank.SubfieldGraphClass
public import B0194.Rank.SubfieldQuotient
public import B0194.Groups.AlgebraicLinearGroups
public import B0194.Groups.HigmanGroup
public import B0194.Rank.IteratedApproximation
public import B0194.Groups.IntegralConjugates
public import B0194.Groups.PositiveCharacteristic
public import B0194.Groups.Completion
public import B0194.Groups.CompactAbelianization
public import B0194.Groups.FreeProPAbelianization
public import B0194.Rank.ProjectiveFactorization
public import B0194.Rank.LocalFiniteness
public import B0194.Rank.LocalizationInjectivity
public import B0194.Analysis.AffiliatedOperators
public import B0194.Analysis.DirectSumLocalization
public import B0194.Analysis.SemisimpleClassT

public section

namespace B0194

universe u

theorem separable_edge_ranks : Statements.SeparableEdgeRanks.{u} := by
  intro G L _ _ T f hf hs d hp hd
  exact rankDenominator_of_separableEdges T f hd hp hf hs

end B0194

namespace B0194

universe u

theorem edge_orbit_ranks : Statements.EdgeOrbitRanks.{u} := by
  intro G _ T h d hp
  exact TreeAction.HasFiniteOrbitsOnInfiniteEdges.rankDenominator_iff (T := T) h hp

end B0194

namespace B0194

universe u

theorem coamenable_edge_ranks : Statements.CoamenableEdgeRanks.{u} := by
  intro G _ T h d hp
  exact TreeAction.rankDenominator_iff_of_coamenableEdges (T := T) h hp

end B0194

namespace B0194

universe u

theorem vertex_rank_groups : Statements.VertexRankGroups.{u} := by
  intro G _ T h
  have hs : ∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x)) := by
    intro x y he
    rcases h x with ha | ⟨_, hh⟩
    · exact selectionPreserved_of_virtuallyIndicable ha _
    · exact selectionPreserved_of_edge (hh y he)
  have hd : ∀ v, ∃ d, 0 < d ∧ RankDenominator (T.stab v) d := by
    intro v
    rcases h v with ha | ⟨hh, _⟩
    · exact exists_rankDenominator_of_virtuallyIndicable ha
    · exact hh
  exact ⟨TreeAction.rankGroup_eq_of_edgeSelection hs hd, TreeAction.rankGroup_eq_of_vertex_lcm hs⟩

theorem amenable_indicable_tree' : Statements.AmenableIndicableTree.{u} :=
  fun _ _ T h => amenable_indicable_tree T h

end B0194

namespace B0194

universe u

theorem local_center_valued_atiyah : Statements.LocalCenterValuedAtiyah.{u} :=
  fun _ _ _ => ⟨centerValuedAtiyah_of_local, centerValuedAtiyah_locallyFinite⟩

theorem center_valued_and_scalar_ranks : Statements.CenterValuedAndScalarRanks.{u} :=
  fun _ _ _ => ⟨fun h => h.rankGroup_eq, centerValuedAtiyah_of_infinite_conjugacy_classes⟩

theorem centerValuedRank_eq {G : Type*} [Group G] {m n : ℕ}
    (A : Mat (MonoidAlgebra ℂ G) m n) : centerValuedRank A = centerRank A := by
  have he : centerRank A = centerDimension (opRange A).topologicalClosure.starProjection := by
    unfold centerRank
    rw [opRange_eq_range]
  rw [he]
  unfold centerValuedRank centerDimension
  congr!

theorem finite_edge_center_ranks : Statements.FiniteEdgeCenterRanks.{u} := by
  intro G _ T hf
  refine ⟨fun L => ?_, T.rankGroup_eq_of_finite_edges hf, centerValuedAtiyah_finite_edges T hf⟩
  simp_rw [centerValuedRank_eq, T.containsCenterRanks_iff hf]
  apply forall_congr'
  intro v
  unfold ContainsCenterRanks
  simp_rw [centerRank_map (T.stab v).subtype_injective]

end B0194

namespace B0194

universe u

theorem finite_window_bounds' : Statements.FiniteWindowBounds.{u} := by
  intro G E _ _ m n A S U hsu hs
  exact ⟨fun _ _ _ q hq => regularRank_window_bounds A q hs hsu hq,
    fun _ _ φ hf => division_window_bounds φ hf hs⟩

theorem ore_hughes_free : Statements.OreHughesFree.{u} := by
  intro G E _ _ _ h
  change LeftOre (MonoidAlgebra E G) at h
  exact ⟨h.uniqueHughesFree, fun _ _ _ hi hc => h.isHughesFree hi hc⟩

theorem amenable_division_ranks : Statements.AmenableDivisionRanks.{u} := by
  intro G E _ _ _ ha
  refine ⟨ha.leftOre.uniqueHughesFree, fun _ _ A _ _ φ hf =>
    ⟨fun _ _ ψ hg => ha.rowRank_eq φ ψ hf hg A, ?_⟩⟩
  intro I l P h
  refine P.regularRank_division_limit ?_ ha φ hf A
  intro g
  by_cases hg : g = 1
  · subst g
    simp
  filter_upwards [h g hg] with i hi
  exact iff_of_false hi hg

end B0194

namespace B0194

universe u

theorem cyclic_twist_approximation : Statements.CyclicTwistApproximation.{u} := by
  intro G I _ P ω H _ hg ht
  obtain ⟨χ, hc, he⟩ := P.exists_height (ω := ω) H hg ht
  refine ⟨χ, hc, ?_⟩
  intro E _ m n A δ hd
  filter_upwards [he (inverseSupport A) δ hd] with i hi
  exact fun _ _ _ t => regularRank_twist_error A _ χ t hd hi

end B0194

namespace B0194

universe u

theorem cyclic_rank_limit : Statements.CyclicRankLimit.{u} :=
  fun _ _ _ P ω h E _ => P.exists_cyclic_rank_limit ω E h

theorem cofinal_abelian_images : Statements.CofinalAbelianImages.{u} :=
  fun _ _ _ hl hs P l hc =>
    FiniteQuotientFamily.EventuallyCofinal.growing (P := P) (l := l) hc hl hs

end B0194
namespace B0194

universe u

theorem uniform_coefficient_bound : Statements.UniformCoefficientBound.{u} :=
  fun _ _ _ P _ h => P.eventually_coefficient_le h

theorem scalar_approximation : Statements.ScalarApproximation.{u} :=
  fun _ _ _ P _ h _ _ => P.scalar_limit h

open scoped Classical in
theorem regular_realization : Statements.RegularRealization.{u} := by
  intro G I _ P ω h E _
  exact ⟨RankUltraproduct ω E P.Q, inferInstance, P.regularEmbedding ω E,
    RankUltraproduct.rank ω E P.Q, P.regularEmbedding_injective ω E h,
    P.isUnit_regularEmbedding ω E h, fun _ _ => RankUltraproduct.faithful ω E P.Q,
    fun _ _ => RankUltraproduct.innerInverse ω E P.Q,
    fun _ => RankUltraproduct.isUnit_iff ω E P.Q, P.tendsto_regularEmbedding ω E⟩

theorem ore_approximation : Statements.OreApproximation.{u} := by
  intro G I _ P l _ h E _ ho
  have hi := P.locallyIndicable h
  have : UniqueProds G := hi.uniqueProds
  exact ⟨hi, LeftOre.uniqueHughesFree ho, fun _ _ φ hf _ _ => P.ore_limit h ho φ hf⟩

end B0194
namespace B0194

universe u

theorem twisted_model_rank : Statements.TwistedModelRank.{u} :=
  fun _ _ _ _ _ _ φ _ => exists_model_rank φ

theorem ore_matrix_models : Statements.OreMatrixModels.{u} := by
  intro k G D _ _ _ φ hl hi ho
  have : UniqueProds G := hl.uniqueProds
  have h : LeftOre (MonoidAlgebra k G) := ho
  refine ⟨fun _ => h.twisted_limit_of_injective φ hi, ?_⟩
  exact ⟨fun ha => dominatesModelLimits_of_twisted_limit φ ha
    (fun _ => h.twisted_limit_of_injective φ hi), fun hd _ _ A => hd.augmentation_le A⟩

end B0194
namespace B0194

universe u

theorem ore_scalar_criterion : Statements.OreScalarCriterion.{u} := by
  intro R _ _ _ ho s hs D _ φ hi m n A
  exact LeftOre.rank_eq_of_scalar_of_injective ho φ hi s hs A

theorem amenable_model_domination : Statements.AmenableModelDomination.{u} := by
  intro G _ k ha h
  have : UniqueProds G := (locallyIndicable_of_augRank_le k h).uniqueProds
  exact ⟨fun _ _ φ hi _ _ => ha.tau_eq_rowRank φ hi, ha.dominatesModelLimits h⟩

theorem coamenable_quotient_bound : Statements.CoamenableQuotientBound.{u} :=
  fun _ _ _ _ _ hn h _ _ => hn.quotient_bound h

end B0194

namespace B0194

universe u v w

theorem unitary_rank_convergence : Statements.UnitaryRankConvergence.{u, v, w} := by
  intro G Q _ _ q I l d σ hd ho hu hm ht m n A
  exact unitary_model_convergence q l d σ hd ho hu hm ht A

theorem model_quotient_bounds : Statements.ModelQuotientBounds.{u, v} := by
  intro G Q _ _ q hq
  refine ⟨fun h => ⟨h.unitary, fun k hd _ _ A => h.quotient_bound k q hq hd A⟩, ?_⟩
  exact fun h hd _ _ A => h.quotient_bound q hq hd A

theorem invertible_model_approximation : Statements.InvertibleModelApproximation.{u, v, w} :=
  fun _ _ => ⟨fun _ => exists_isUnit_rank_sub_le,
    fun _ _ _ _ _ _ h => h.invertible_approximation⟩

theorem invertible_model_criterion : Statements.InvertibleModelCriterion.{u, v, w} := by
  intro G k D _ _ _ φ ht
  exact ⟨fun I ω d => tendsto_twistedModel_of_invertible φ ω d (ht I ω d),
    augmentation_iff_of_invertible φ ht⟩

end B0194

namespace B0194

universe u v w z

theorem hughes_free_cyclic_twist : Statements.HughesFreeCyclicTwist.{u, v, w, z} := by
  intro G E D _ _ _ φ hf H hg χ hc C _ _ b T m n A
  exact rowRank_cyclicMatrix φ χ id T A b hf hg hc

theorem hughes_free_coefficient_bound : Statements.HughesFreeCoefficientBound.{u, v, w} :=
  fun _ _ hl => hl.exists_coefficient

theorem hughes_free_invertible_sum : Statements.HughesFreeInvertibleSum.{u, v, w} :=
  fun _ _ _ _ _ _ hl _ hf _ ht _ => hf.isUnit_divisionSum hl ht

theorem finite_image_factorization : Statements.FiniteImageFactorization.{u, v, w} := by
  intro G E _ _ T ht m n r A hr M
  rintro ⟨X, Y, he⟩
  exact ⟨fun _ P _ hp => P.limit_of_factorization hp ht A X Y he hr,
    fun hl _ _ _ hf => hf.rank_of_factorization hl ht A X Y he hr⟩

theorem model_factorization : Statements.ModelFactorization.{u, v, w, z} := by
  intro G k D _ _ _ hl φ hf T ht m n r A hr M
  rintro ⟨X, Y, he⟩ I ω d σ hs
  exact hf.model_limit_of_factorization hl ht A X Y he hr hs

theorem twisted_scalar_approximation : Statements.TwistedScalarApproximation.{u, v, w, z} :=
  fun _ _ _ _ _ _ hl _ hf _ _ _ _ hs _ hx => hf.tendsto_scalar_model hl hs hx

end B0194

namespace B0194

universe u v w z

theorem cyclic_model_rank : Statements.CyclicModelRank.{u, v, w, z} := by
  intro G k D _ _ _ φ hf H hg χ hc N σ C _ _ b T m n A l s e f
  exact rowRank_twistedModel_cyclicExpansion φ χ b σ T A e f hf hg hc

theorem cyclic_model_limit : Statements.CyclicModelLimit.{u, v, w, z} :=
  fun _ _ _ _ _ _ φ hf _ => IsHughesFree.exists_cyclic_model_limit φ hf

theorem cyclic_regular_limit : Statements.CyclicRegularLimit.{u, v} :=
  fun _ _ _ P => P.exists_invariant_regular_limit

theorem division_closure_comparison : Statements.DivisionClosureComparison.{u} :=
  fun _ _ _ _ _ h => SylvesterRank.LeOn.divisionClosure h

theorem division_rank_extension : Statements.DivisionRankExtension.{u, v, w} :=
  fun _ _ _ _ _ _ => divisionRank_extension

theorem division_rank_equivalence : Statements.DivisionRankEquivalence.{u, v, w} :=
  fun _ _ _ _ _ _ => rowRank_eq_iff_unique_equiv

end B0194

namespace B0194

universe u v w

theorem hughes_free_cyclic_criterion : Statements.HughesFreeCyclicCriterion.{u, v, w} :=
  fun _ _ _ _ _ _ => isHughesFree_iff_cyclicInvariant

theorem division_closure_linearization : Statements.DivisionClosureLinearization.{u} :=
  fun _ _ => SylvesterRank.divisionClosure_linearization

theorem integral_division_closure : Statements.IntegralDivisionClosure.{u} :=
  fun _ _ r hz hu T => r.integral_iff_isUnit T hz hu

theorem integral_average : Statements.IntegralAverage.{u} :=
  fun _ _ r s h _ _ A => r.eq_of_integral_average s h A

end B0194

namespace B0194

universe u v w

theorem division_closure_extension : Statements.DivisionClosureExtension.{u, v, w} :=
  fun _ _ _ _ _ _ => divisionClosure_extension

theorem cyclic_division_closure : Statements.CyclicDivisionClosure.{u, v, w} := by
  intro G E U _ _ _ φ p hz hu r hr H χ h C _ _ b
  exact h.divisionClosure_extension φ χ b p hz hu hr

theorem toeplitz_product : Statements.ToeplitzProduct.{u} :=
  fun _ _ => rank_toeplitzSection_mul

theorem toeplitz_lower_bound : Statements.ToeplitzLowerBound.{u} :=
  fun _ _ => rank_toeplitzSection_lower

theorem laurent_rank : Statements.LaurentRank.{u, v, w} := by
  intro G E U _ _ _ φ p hz hu r hr H χ h x X hx
  exact hx.rank p hz hu hr h

end B0194

namespace B0194

universe u v w

theorem laurent_inversion : Statements.LaurentInversion.{u, v, w} := by
  intro G E U _ _ _ φ p hz hu r hr H χ hc x X hx
  refine ⟨fun _ _ hy => hx.eq_iff p hz hu hr hc hy, ?_, hx.exists_inverse p hz hu hr hc⟩
  intro hne hn
  obtain ⟨d, hd, hnu, hl, _⟩ := hx.exists_nonunit_coefficient p hz hu hr hc hne hn
  exact ⟨d, hd, hnu, hl⟩

end B0194

namespace B0194

universe u v w

theorem cyclic_integrality : Statements.CyclicIntegrality.{u, v, w} := by
  intro G E U _ _ _ φ p hz hu r hr hc
  exact ⟨fun _ => isUnit_of_cyclicInvariant p hz hu hr hc,
    integral_of_cyclicInvariant p hz hu hr hc⟩

theorem integral_regular_limit : Statements.IntegralRegularLimit.{u, v} :=
  fun _ _ _ P ω h => P.integral_regular_limit ω h

end B0194

namespace B0194

universe u v w z

theorem cyclic_hughes_free : Statements.CyclicHughesFree.{u, v, w} := by
  intro G E U _ _ _ φ p hz hu r hr hc
  have he (H : Subgroup G) (χ : H →* Multiplicative ℤ) :
      CyclicInvariant r χ ↔ CyclicInvariant (p.comap φ) χ := by
    constructor <;> intro hh C _ _ b T a c M i j e f
    · rw [SylvesterRank.comap_rank, SylvesterRank.comap_rank, ← hr, ← hr]
      exact hh C b T a c M i j e f
    · rw [hr, hr]
      exact hh C b T a c M i j e f
  have hd : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant (p.comap φ) χ := by
    intro H hn hg
    obtain ⟨χ, hp, hh⟩ := hc H hn hg
    exact ⟨χ, hp, (he H χ).mp hh⟩
  have hi := injective_of_cyclicInvariant φ p hz hu hd
  exact ⟨hi, fun H χ => (he H χ).mpr (cyclicInvariant_all φ p hz hu hd H χ),
    exists_hughesFree_of_cyclicInvariant φ p hi hz hu hd⟩

theorem scalar_extension_models : Statements.ScalarExtensionModels.{u, v, w, z} := by
  intro G I k K D L _ _ _ _ _ i φ ψ hf hg hl ω d σ hs m n A
  exact hf.tendsto_twistedModel_mapRingHom i hg hl ω d σ hs A

theorem growing_augmentation : Statements.GrowingAugmentation.{u, v} := by
  intro G I _ P l _ h
  exact ⟨fun _ ha => ⟨P.dominatesModelLimits_of_augmentation h ha,
    fun _ _ q hq hs _ _ => P.sofic_quotient_bound h ha q hq hs⟩,
    fun ha => ⟨P.complex_dominatesModelLimits h ha,
      fun _ _ q hq hs _ _ => P.unitary_quotient_bound h ha q hq hs⟩⟩

theorem growing_integral_twists : Statements.GrowingIntegralTwists.{u} :=
  fun _ _ _ P _ _ h => P.integral_twists h

end B0194

namespace B0194

universe u v w z t

theorem sylvester_rank_realization : Statements.SylvesterRankRealization.{u} :=
  fun _ _ r => r.exists_realization

theorem cyclic_invariant_rank : Statements.CyclicInvariantRank.{u, v} :=
  fun _ _ _ _ r => r.hughesFree_of_cyclicInvariant

theorem locally_indicable_ranks : Statements.LocallyIndicableRanks.{u} := by
  intro G _ hl
  exact ⟨hl.integralRanks, hl.integralRanks.centerValuedAtiyah,
    fun _ π => ⟨hl.twists π, bettiTwists_of_twists π (hl.twists π)⟩,
    hl.exists_hughesFree_subfield⟩

theorem augmentation_scalar_extension : Statements.AugmentationScalarExtension.{u, v, w, z, t} := by
  intro G k K D F _ _ _ _ _ _ φ ψ hf hf' hl ha m n A
  exact hf.augmentation_extension hf' hl ha A

end B0194

namespace B0194

universe u v w z

theorem cyclic_rank_domination : Statements.CyclicRankDomination.{u, v} := by
  intro G E _ _ p H χ
  exact exists_dominating_cyclicRank (RingHom.id _) p χ

theorem hughes_free_maximality : Statements.HughesFreeMaximality.{u, v, w} := by
  intro G E D _ _ _ φ hl hf
  exact ⟨hf.isMaximalRank hl, hf.rank_eq_of_full hl⟩

theorem indicable_maximality : Statements.IndicableMaximality.{u} := by
  intro G _
  exact ⟨maximalRank_of_coamenable_indicable, fun hl =>
    ⟨fun H => (hl.subgroup H).isMaximalRank, fun _ => hl.markedApproximation⟩⟩

theorem indicable_marked_convergence : Statements.IndicableMarkedConvergence.{u, v, w, z} := by
  rintro F G _ _ I Q _ q p l he ⟨H, hh, hl⟩ m n A
  exact MarkedConvergence.tendsto_of_maximal_range (q := q) (p := p) (l := l) he
    (maximalRank_of_coamenable_indicable H hh hl ⊤) A

end B0194

namespace B0194

open MatrixLocalization

universe u v w z

theorem maximal_division_rank_localization :
    Statements.MaximalDivisionRankLocalization.{u, v, z} := by
  intro R D _ _ φ hc
  refine ⟨Localization φ, inferInstance, inclusion φ, canonical φ,
    ⟨inverts φ, fun _ _ f => existsUnique_lift φ f⟩,
    canonical_comp φ, canonical_surjective φ hc, ⟨?_, ?_⟩, ?_⟩
  · intro hm
    exact ⟨(divisionRank D).comap (canonical φ), trivial, fun p _ => unique_rank φ hc hm p _⟩
  · rintro ⟨r, _, hr⟩
    exact maximal_of_unique_rank φ fun p q => (hr p trivial).trans (hr q trivial).symm
  · exact fun hm => ⟨rank_eq φ hc hm, common_kernel φ hc hm⟩

theorem hughes_free_localization : Statements.HughesFreeLocalization.{u, v, w, z} := by
  intro G E D _ _ _ φ hl hf
  obtain ⟨L, _, i, f, hi, he, hs, hu, hr⟩ :=
    maximal_division_rank_localization.{max u v, w, z} _ _ φ hf.2.1
  exact ⟨L, inferInstance, i, f, hi, he, hs, hu.mp (hf.isMaximalRank hl), hr (hf.isMaximalRank hl)⟩

end B0194

namespace B0194

universe u v w z

theorem maximal_rank_derivations : Statements.MaximalRankDerivations.{u, v, w} := by
  intro R D _ _ φ hc hm S _ p hz hu m n _ _ f g d hd
  exact existsUnique_matrix_derivation φ hc hm p hz hu f g d hd

theorem hughes_free_matrix_derivations : Statements.HughesFreeMatrixDerivations.{u, v, w, z} := by
  intro G E D _ _ _ φ hl hf F _ m n _ _ f g d hd
  exact hf.existsUnique_matrix_derivation hl f g d hd

end B0194

namespace B0194

universe u v w

theorem laurent_specialization : Statements.LaurentSpecialization.{u, v, w} := by
  intro G E D _ _ _ φ H χ x X h
  exact h.mem_subfield

theorem retract_centralizer : Statements.RetractCentralizer.{u, v, w} := by
  intro M E D _ _ _ φ hf hl G p hp c hd x hx
  exact hf.centralizer_retract hl p hp c hd x hx

theorem subgroup_centralizers : Statements.SubgroupCentralizers.{u, v, w} := by
  intro G _ hl
  exact hl.exists_centralizer_extension

end B0194

namespace B0194

universe u

theorem induced_projected_solutions : Statements.InducedProjectedSolutions.{u} := by
  intro H G _ _ i hi hp ι _ X Y hx hy
  let W : InvariantSubspace ι H := ⟨X, (TreeAction.isInvariantSpace_iff _).mp hx⟩
  have he : Y = (induced hi W).1 := by
    ext y
    rw [hy, mem_induced]
    constructor
    · exact fun h g => h g _ (fun _ _ => rfl)
    intro h g x h'
    have hxy : x = homRestrict hi ι (rightTranslate g y) :=
      lp.ext (funext fun p => h' p.1 p.2)
    rw [hxy]
    exact h g
  rw [he]
  exact isProjectedSolution_induced_iff hi hp W

theorem virtually_indicable_tree_ranks : Statements.VirtuallyIndicableTreeRanks.{u} := by
  intro G _ T hv
  have hs := TreeAction.selectionPreserved_of_virtual hv
  have hd := fun v => (hv v).denominator
  exact ⟨TreeAction.rankGroup_eq_of_edgeSelection hs hd,
    fun _ => TreeAction.rankDenominator_iff_of_edgeSelection hs,
    TreeAction.centerValuedAtiyah_of_edgeSelection hs hd⟩

theorem local_tree_ranks : Statements.LocalTreeRanks.{u} := by
  intro G _ T h
  constructor
  · intro hi
    have hg := TreeAction.integralRanks_of_local h hi
    exact ⟨hg, hg.centerValuedAtiyah⟩
  intro hv
  have hc := TreeAction.centerValuedAtiyah_of_local h (fun v => (hv v).1) (fun v => (hv v).2)
  exact ⟨hc, hc.rankGroup_subfield⟩

end B0194

namespace B0194

universe u v w z

theorem largest_compatible_rank : Statements.LargestCompatibleRank.{u} := by
  intro G _ T h p hp m n M
  exact TreeAction.rank_le_of_agreesOnSubgroup (TreeAction.selectionPreserved_of_local h) p hp M

theorem vertex_rank_convergence : Statements.VertexRankConvergence.{u, v, w, z} := by
  intro G _ T h F _ I Q _ q p l hq hc
  exact MarkedConvergence.rankConvergence_iff_of_tree (T := T) (q := q) (p := p) (l := l)
    hc hq (TreeAction.selectionPreserved_of_local h)

theorem local_tree_approximation : Statements.LocalTreeApproximation.{u, v, w, z} := by
  intro G _ T h
  refine ⟨TreeAction.maximal_vnRank_of_local_stabilizers h,
    TreeAction.subgroup_maximal_vnRank_of_local_stabilizers h, ?_⟩
  intro F _ I Q _ q p l hc m n A
  exact TreeAction.tendsto_vnRank_of_local_stabilizers h hc A

end B0194

namespace B0194

universe u v w z

theorem tree_twist_bound : Statements.TreeTwistBound.{u} := by
  intro G _ T d π h m n A
  exact TreeAction.vnRank_twist_le_of_local π h A

theorem local_tree_twist : Statements.LocalTreeTwist.{u} := by
  intro G _ T d π h
  have ht := TreeAction.twists_of_stabilizers π (T := T) (fun v => (h v).imp_right And.left)
    (fun v => (h v).elim (fun hl => twists_of_local_virtuallyLocallyIndicable hl _) And.right)
  exact ⟨ht, bettiTwists_of_twists π ht⟩

theorem free_quotient_rank : Statements.FreeQuotientRank.{u} := by
  intro G α _ q p h m n A
  exact rank_le_of_free_quotient q p h A

theorem free_series_ranks : Statements.FreeSeriesRanks.{u} := by
  intro H G _ _ i h
  refine ⟨fun _ => h.denominator_iff, h.rank_eq, ?_⟩
  intro d π ht
  exact ⟨h.twists π ht, bettiTwists_of_twists π (h.twists π ht)⟩

theorem free_series_approximation : Statements.FreeSeriesApproximation.{u, v, w, z} := by
  intro H G _ _ i h F _ I Q _ q p l hq hc
  exact h.rankConvergence_iff (q := q) (p := p) (l := l) hc hq

end B0194

namespace B0194

universe u

theorem rectangular_inverse_realization : Statements.RectangularInverseRealization.{u} := by
  intro R _ r
  refine ⟨PP.End r, inferInstance, PP.scalar r, PP.endRank r, fun _ _ => PP.endRank_map r,
    fun _ _ => PP.matrixRank_faithful, PP.endRank_isUnit r, ?_⟩
  intro m n A E F hea haf he hf
  apply PP.exists_cornerInverse r A E F hea haf
  · rwa [r.rankOf_fin, r.rankOf_fin]
  rwa [r.rankOf_fin, r.rankOf_fin]

end B0194

namespace B0194

universe u

theorem triangular_matrix_rank : Statements.TriangularMatrixRank.{u} := by
  intro R _ D h
  refine ⟨D.rank h, ?_⟩
  intro m n A
  dsimp only
  have ha : D.normalization * (D.rank h).rank A = D.value A :=
    mul_div_cancel₀ _ h.ne'
  rw [ha]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [TriangularSystem.diagonalValue, SylvesterRank.rankOf_fin] using
      D.diagonalValue_le A
  · intro hz
    simpa only [TriangularSystem.diagonalValue, SylvesterRank.rankOf_fin] using
      D.value_of_diagonal A hz
  · intro s hc hs ht
    constructor
    · simpa only [SylvesterRank.rankOf_fin] using D.matching_le A s hc hs ht
    intro he hv hz
    simpa only [SylvesterRank.rankOf_fin] using D.value_matching A s hc hs ht he hv hz

end B0194

namespace B0194

open triangularSubring

universe u v

theorem minimum_intersection : Statements.MinimumIntersection.{u, v} := by
  intro S T _ _ f p q hc
  refine ⟨_, _, cornerRank f Bool p q, _, _, agree f Bool p q hc false true,
    fun _ _ => rank_copyHom f Bool p q hc false, fun _ _ => rank_copyHom f Bool p q hc true,
    ?_⟩
  intro ι κ μ _ _ _ A B
  dsimp only
  simp only [intersectionDimension_eq_length, dimension_eq_length]
  refine ⟨doubleIntersection_isLUB f p q hc A B, ?_⟩
  intro V _ s a b he ha hb
  apply doubleIntersection_le f p q hc A B
  intro α β _ _ C D
  have hm {ν : Type} (X : Matrix α ν S) : (X.map f).map a = (X.map f).map b :=
    Matrix.ext fun i j => DFunLike.congr_fun he (X i j)
  have hl := PP.length_le_double a b q s ha hb A B (C.map f) (D.map f) (hm C) (hm D)
  rw [PP.length_map f p q hc, add_comm] at hl
  exact sub_le_iff_le_add.mpr hl

end B0194

namespace B0194

open triangularSubring

universe u

theorem greatest_amalgamated_rank : Statements.GreatestAmalgamatedRank.{u} := by
  intro S T R _ _ _ f a b he hgen lift q
  let p := q.comap f
  have hc : ∀ m n (A : Mat S m n), q.rank (A.map f) = p.rank A := fun _ _ _ => rfl
  obtain ⟨L, hl, hr⟩ := lift _ (copyHom f Bool p q hc false) (copyHom f Bool p q hc true)
    (agree f Bool p q hc false true)
  exact ⟨inducedRank f p q L, inducedRank_compatible f p q hc a b L hl hr,
    fun s hs => le_inducedRank f p q hc a b he hgen L hl hr s hs.1 hs.2⟩

end B0194

namespace B0194

universe u v w z

theorem complex_center_class_t : Statements.ComplexCenterClassT.{u} := by
  intro G _ h d hd
  have hc := h.center (d := d) ⟨hd.1, hd.2.1⟩
  refine ⟨hc, ?_⟩
  rintro (hi | he) k
  · exact centerValuedAtiyah_of_infinite_conjugacy_classes hi (hc.rankGroup_subfield k)
  · exact hc.of_exponent_two he k

theorem graph_class_transfer : Statements.GraphClassTransfer.{u, v, w, z} := by
  intro G H _ _ h f hf
  have ht := h.twistPreimages.comap f hf
  refine ⟨ht.1.maximal, fun _ π => ⟨ht.twists π, bettiTwists_of_twists π (ht.twists π)⟩, ?_⟩
  intro F _ I Q _ q p l hc m n A
  exact ht.1.tendsto (q := q) (p := p) (l := l) hc A

end B0194

namespace B0194

universe u v w z

theorem complex_relative_transfer : Statements.ComplexRelativeTransfer.{u, v, w, z} := by
  intro G H _ _ hh f
  have ht := hh.transfersOver _ _ _ (RelativeExtension.ker f)
  refine ⟨ht.rank_eq, ?_, fun _ _ _ _ _ q p l hc => hh.rankConvergence_iff f
    (q := q) (p := p) (l := l) hc⟩
  intro d π h
  exact ⟨ht.twists π h, bettiTwists_of_twists π (ht.twists π h)⟩

end B0194

namespace B0194

universe u v

theorem amenable_class_extensions : Statements.AmenableClassExtensions.{u,v} := by
  refine ⟨fun G _ _ _ h => ClassB.extensions.{u,v} h G, ?_⟩
  intro G _ d π h
  have ht := twists_of_classB_range π h
  exact ⟨ht, bettiTwists_of_twists π ht⟩

end B0194

namespace B0194

universe u v w z

theorem commuting_action_approximation : Statements.CommutingActionApproximation.{u,v,w,z} := by
  intro G _ hg F _ I q X l h
  exact h.converges hg

theorem relative_commuting_actions : Statements.RelativeCommutingActions.{u,v,w,z} := by
  intro G H _ _ hh f
  refine ⟨CommutingActions.HasApproximation.extension hh f, ?_⟩
  intro F _ I q X l h
  exact CommutingActions.relative_iff h hh f

end B0194

namespace B0194

universe u v w z

theorem tracial_approximation : Statements.TracialApproximation.{u,v,w,z} := by
  intro G _ F _ I q Y l h
  exact ⟨h.converges, fun _ _ hh f => h.relative hh f⟩

end B0194

namespace B0194

theorem quotient_class_examples.{u} : Statements.QuotientClassExamples.{u} := by
  refine ⟨classQ_of_extension, fun G _ n => classQ_of_treeProduct n G, ?_,
    HigmanGroup.classT, HigmanGroup.torsionFree, HigmanGroup.integralRanks⟩
  exact classQ_of_generalLinearGroups fun k _ => finite_stabilizers_of_positive_characteristic k

end B0194

namespace B0194

universe u v w z

theorem separable_edge_images : Statements.SeparableEdgeImages.{u} := by
  intro G L _ _ T f hf
  exact ⟨fun hL => isTorsionFree_of_separableEdges T f hL hf,
    fun hs d hd hL => separable_edge_ranks G L T f hf hs d hd hL⟩

theorem hughes_free_division_ranks : Statements.HughesFreeDivisionRanks.{u, v, w, z} := by
  intro G E D _ _ _ φ hl hf
  exact ⟨hughes_free_maximality G E D φ hl hf, hughes_free_localization G E D φ hl hf,
    hughes_free_matrix_derivations G E D φ hl hf⟩

theorem IntegralRanks.isTorsionFree {G : Type*} [Group G] (h : IntegralRanks G) :
    IsTorsionFree G := by
  intro g hg
  let : Fintype (Subgroup.zpowers g) := Fintype.ofEquiv _ (finEquivZPowers hg)
  obtain ⟨z, hz⟩ := h 1 1 (Matrix.of fun _ _ => average (Subgroup.zpowers g) ℂ)
  have hv := vnRank_average (F := Subgroup.zpowers g)
    (Matrix.of fun _ _ => average (Subgroup.zpowers g) ℂ) rfl
  have hc : Fintype.card (Subgroup.zpowers g) = orderOf g :=
    (Fintype.card_congr (finEquivZPowers hg)).symm.trans (Fintype.card_fin _)
  rw [hv, hc] at hz
  have hp : (orderOf g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.orderOf_pos.ne'
  have h1 : (((orderOf g : ℤ) * z : ℤ) : ℝ) = 1 := by
    push_cast
    rw [← hz, one_div, mul_inv_cancel₀ hp]
  have ho : (orderOf g : ℤ) = 1 :=
    Int.eq_one_of_mul_eq_one_right (by positivity) (by exact_mod_cast h1)
  exact orderOf_eq_one_iff.mp (by exact_mod_cast ho)

end B0194
