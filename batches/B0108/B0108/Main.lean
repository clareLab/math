module

public import B0108.Cocycle.Reduction
public import B0108.Cocycle.Entropy
public import B0108.Cocycle.Sharpness

@[expose] public section

namespace B0108

open B0039

theorem cocycle_reduction : Statements.CocycleReduction :=
  cocycleReduction

theorem cocycle_entropy_bound : Statements.CocycleEntropyBound :=
  cocycleEntropyBound

theorem cocycleReductionPossiblyEmpty_iff_finite :
    CocycleReductionPossiblyEmpty ↔ ∀ (Γ : Type) [Group Γ] (S : Finset Γ),
      Subgroup.closure (S : Set Γ) = ⊤ → HadamardFixedPointProperty Γ → Finite Γ :=
  ⟨finite_of_cocycleReductionPossiblyEmpty,
    cocycleReductionPossiblyEmpty_of_finite cocycleReduction⟩

theorem cocycleEntropyBoundSignedHS_iff_not_noHadamardExpanders :
    CocycleEntropyBoundSignedHS ↔ ¬ NoHadamardExpanders :=
  ⟨not_noHadamardExpanders_of_cocycleEntropyBoundSignedHS,
    cocycleEntropyBoundSignedHS_of_not_noHadamardExpanders⟩

end B0108
