module

public import B0199.Moment.Generating
public import B0199.Theorems.Curves
public import B0199.Theorems.DualSelmer
public import B0199.Theorems.Selmer
public import B0199.Pieces.DualSelmer
public import B0199.Realizations.LieBettiIdentity

@[expose] public section

namespace B0199

open B0199.Cyclic

theorem generating_classes : Statements.GeneratingClassesOdd :=
  Moment.Assembly.generatingClassesOdd

theorem selmer_vanishing : Statements.SelmerVanishing :=
  ⟨fun _ hE _ _ hp2 _ _ _ _ _ _ _ _ hA hS =>
    rationalSelmerVanishing_of_sparse hE (selmer_bad generating_classes hE hp2 hA hS),
  fun _ hE _ _ hp2 _ _ _ _ _ _ _ _ hA =>
    rationalSelmerVanishing_of_dualSelmer generating_classes hE.toSelmerHypotheses hp2 hA
      (dualSelmer_of_lieBetti hE hp2 hA (lieBettiIdentity hE hA))⟩

theorem diophantine_stability : Statements.DiophantineStability := by
  refine ⟨fun _ _ hE p _ hp2 F L _ _ _ _ _ _ _ _ X hA hS hX hXS => ?_,
    fun _ _ hE p _ hp2 F L _ _ _ _ _ _ _ _ X hA hX => ?_⟩
  · exact curveStability_of_sparse hE hA
      (fun i => selmer_bad generating_classes hE.toSelmerHypotheses hp2 (hA i) (hS i)) hX
      fun j => selmer_bad generating_classes hE.toSelmerHypotheses hp2
        (hE.abelJacobi p F L (X j) (hX j)).1 (hXS j)
  · have hJ : ∀ j, (X j).jacobian ∈ _ := fun j => (hE.abelJacobi p F L (X j) (hX j)).1
    have hG := hE.toGeneralSelmerHypotheses
    exact curveStability_of_dualSelmer generating_classes hE.toStabilityHypotheses hp2 hA
      (fun i => dualSelmer_of_lieBetti hG hp2 (hA i) (lieBettiIdentity hG (hA i))) hX
      fun j => dualSelmer_of_lieBetti hG hp2 (hJ j) (lieBettiIdentity hG (hJ j))

end B0199
