module

public import B0206.Embedding.Final
public import B0206.Interpolation.Final
public import B0206.Dual.Final
public import B0206.Mixed.Final
public import B0206.Mixed.DualCritical
public import B0206.Statements.Main
public import B0206.Banach.Ultraproduct
public import B0206.Banach.Permanence
public import B0206.Banach.Khintchine
public import B0206.Banach.EuclideanDistance
public import B0206.Banach.EllTwoReflexive
public import B0206.Optimal.HeisenbergLattice
public import B0206.Optimal.StepOne
public import B0206.Optimal.LatticeEmbedding
public import B0206.Polynomial.Final
public import B0206.Forest.Result

public section

namespace B0206

namespace Parts

theorem wNormIsNorm : Auxiliary.WNormIsNorm :=
  Interpolation.wNormIsNorm

theorem coupleEquivalence : Auxiliary.CoupleEquivalence :=
  Interpolation.coupleEquivalence

theorem kDual : Auxiliary.KDual :=
  Interpolation.kDual

theorem coupleDuality : Auxiliary.CoupleDuality :=
  Interpolation.coupleDuality

theorem ellOneEllInf : Auxiliary.EllOneEllInf :=
  Interpolation.ellOneEllInf

theorem forestCoupleNorms : Auxiliary.ForestCoupleNorms :=
  Interpolation.forestCoupleNorms

theorem forestNormComparison : Auxiliary.ForestNormComparison :=
  Interpolation.forestNormComparison

theorem pathVariationBounds : Auxiliary.PathVariationBounds :=
  Interpolation.pathVariationBounds

theorem greedyMarking : Auxiliary.GreedyMarking :=
  Interpolation.greedyMarking

theorem ultraproductExists : Auxiliary.UltraproductExists :=
  Banach.ultraproductExists

theorem matrixPermanence : Auxiliary.MatrixPermanence :=
  Banach.matrixPermanence

theorem typeFromMatrix : Auxiliary.TypeFromMatrix :=
  Banach.typeFromMatrix

theorem euclidFromOrtho : Auxiliary.EuclidFromOrtho :=
  Banach.euclidFromOrtho

theorem ellTwoSum : Auxiliary.EllTwoSum :=
  Banach.ellTwoSum

theorem abelianCarnotEuclidean : Auxiliary.AbelianCarnotEuclidean :=
  Optimal.abelianCarnotEuclidean

theorem euclideanIntoCarnot : Auxiliary.EuclideanIntoCarnot :=
  Optimal.euclideanIntoCarnot

theorem heisenbergLatticeFacts : Auxiliary.HeisenbergLatticeFacts :=
  Optimal.heisenbergLatticeFacts

theorem forestDualityAndVariation :
    Auxiliary.ForestDuality ∧ Auxiliary.BlockVariationBounds ∧ Auxiliary.DualCoupleNorms :=
  Dual.forestDualityAndVariation kDual coupleDuality ellOneEllInf greedyMarking wNormIsNorm
    forestCoupleNorms

theorem finiteSetForests : Auxiliary.FiniteSetForests :=
  Forest.finiteSetForests Polynomial.existsTaylorData

end Parts

open Parts B0206.Base

theorem nonSuperReflexiveLogLowerBound : Statements.NonSuperReflexiveLogLowerBound :=
  Optimal.nonSuperReflexiveLogLowerBound

theorem heisenbergBallsNotSuperReflexive : Statements.HeisenbergBallsNotSuperReflexive :=
  Optimal.heisenbergBallsNotSuperReflexive

theorem heisenbergForcesLogDistortion : Statements.HeisenbergForcesLogDistortion :=
  Optimal.heisenbergForcesLogDistortion

theorem forestInterpolation : Statements.ForestInterpolation :=
  Mixed.forestInterpolationBounds wNormIsNorm coupleEquivalence forestCoupleNorms
    pathVariationBounds forestDualityAndVariation.1 forestDualityAndVariation.2.1
    forestDualityAndVariation.2.2 matrixPermanence euclidFromOrtho

theorem Parts.carnotEmbeddingTheorems :
    Statements.CarnotUniversalLogTarget ∧ Statements.CarnotUniversalTypeTwoTarget ∧
      Statements.CarnotUniversalCotypeTwoTarget ∧ Statements.CarnotSeparableTargets ∧
      Statements.CarnotUniversalLogTargetSharp ∧ Statements.DiscreteReflexiveTargets ∧
      Statements.HeisenbergLatticeReflexiveTargets ∧ Statements.CarnotLatticeReflexiveTargets :=
  Embedding.carnotEmbeddingTheorems wNormIsNorm forestCoupleNorms forestNormComparison
    forestInterpolation
    ultraproductExists matrixPermanence typeFromMatrix euclidFromOrtho ellTwoSum
    abelianCarnotEuclidean euclideanIntoCarnot heisenbergLatticeFacts
    heisenbergForcesLogDistortion finiteSetForests

theorem carnotUniversalLogTarget : Statements.CarnotUniversalLogTarget :=
  carnotEmbeddingTheorems.1

theorem carnotUniversalTypeTwoTarget : Statements.CarnotUniversalTypeTwoTarget :=
  carnotEmbeddingTheorems.2.1

theorem carnotUniversalCotypeTwoTarget : Statements.CarnotUniversalCotypeTwoTarget :=
  carnotEmbeddingTheorems.2.2.1

theorem carnotSeparableTargets : Statements.CarnotSeparableTargets :=
  carnotEmbeddingTheorems.2.2.2.1

theorem carnotUniversalLogTargetSharp : Statements.CarnotUniversalLogTargetSharp :=
  carnotEmbeddingTheorems.2.2.2.2.1

theorem discreteReflexiveTargets : Statements.DiscreteReflexiveTargets :=
  carnotEmbeddingTheorems.2.2.2.2.2.1

theorem heisenbergLatticeReflexiveTargets : Statements.HeisenbergLatticeReflexiveTargets :=
  carnotEmbeddingTheorems.2.2.2.2.2.2.1

theorem carnotLatticeReflexiveTargets : Statements.CarnotLatticeReflexiveTargets :=
  carnotEmbeddingTheorems.2.2.2.2.2.2.2

theorem universal_carnot_target : Statements.UniversalCarnotTarget := by
  obtain ⟨X, i1, i2, i3, hall, hloc, htc⟩ := carnotUniversalLogTarget
  refine ⟨X, i1, i2, i3, hall, hloc, htc, fun hIn n hn D hD => ?_⟩
  have hH : Statements.ContainsHeisenberg X := by
    obtain ⟨f, c, hc, hb⟩ := hall HeisenbergAlgebra HeisenbergAlgebra.stratification
    exact ⟨f, c, 4, hc, hb⟩
  exact heisenbergForcesLogDistortion ⟨hIn.uniformConvexity, hIn.powerType, hIn.ballDistortion⟩ X
    (Or.inr hH) n hn D hD

theorem carnot_targets_of_type_or_cotype_two : Statements.CarnotTargetsOfTypeOrCotypeTwo :=
  ⟨carnotUniversalTypeTwoTarget, carnotUniversalCotypeTwoTarget⟩

theorem reflexive_targets_for_carnot_lattices : Statements.ReflexiveTargetsForCarnotLattices :=
  ⟨fun h => ⟨discreteReflexiveTargets ⟨h.finiteDetermination⟩,
      heisenbergLatticeReflexiveTargets ⟨h.finiteDetermination⟩⟩,
    fun h => carnotLatticeReflexiveTargets ⟨⟨h.finiteDetermination⟩, h.wordMetricBound⟩⟩

theorem forest_interpolation_bounds : Statements.ForestInterpolationBounds := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := forestInterpolation
  obtain ⟨h7, h8, h9⟩ := Mixed.dual_critical_interpolation wNormIsNorm coupleEquivalence
    forestCoupleNorms pathVariationBounds forestDualityAndVariation.1
    forestDualityAndVariation.2.1 forestDualityAndVariation.2.2 matrixPermanence euclidFromOrtho
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end B0206
