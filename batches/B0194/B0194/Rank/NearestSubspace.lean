module

public import B0194.Rank.InducedKernel

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace

universe u

variable {G H ι : Type u} [Group G] [Group H] [Fintype ι]
  {i : H →* G} (hi : Function.Injective i)

theorem PPSubspace.inducedSelectionProblem (W : InvariantSubspace ι G) :
    IsSelectionProblem length (fun X : PPSubspace ι H => dim (W ⊓ induced hi X.1)) where
  dimension := PPSubspace.dimension
  mono _ _ h := (isDimension.isSelectionProblem_inf W).mono (induced_mono hi h)
  supermodular x y := by
    rw [coe_sup, coe_inf, induced_inf, induced_sup]
    exact (isDimension.isSelectionProblem_inf W).supermodular _ _
  sub_le x y h := by
    have hu := (isDimension.isSelectionProblem_inf W).sub_le _ _
      (induced_mono hi (show x.1 ≤ y.1 from h))
    rw [dim_induced, dim_induced] at hu
    exact hu

theorem exists_greatest_nearest_subspace (W : InvariantSubspace ι G) :
    ∃ X : InvariantSubspace ι H, PPClosure X ∧
      ∀ Y : InvariantSubspace ι H, PPClosure Y →
        dimDist dim W (induced hi X) ≤ dimDist dim W (induced hi Y) ∧
        (dimDist dim W (induced hi Y) ≤ dimDist dim W (induced hi X) → Y ≤ X) := by
  let h := PPSubspace.inducedSelectionProblem hi W
  let x := h.greatestMaximizer (1/2)
  refine ⟨x.1, x.2, fun Y hy => ?_⟩
  have ha := h.objective_le_greatestMaximizer (1/2) ⟨Y, hy⟩
  change dim (W ⊓ induced hi Y) - 1 / 2 * dim Y ≤
    dim (W ⊓ induced hi x.1) - 1 / 2 * dim x.1 at ha
  rw [dimDist, dimDist, dim_induced, dim_induced]
  refine ⟨by linarith, fun he => ?_⟩
  apply h.le_greatestMaximizer (1/2) ⟨Y, hy⟩
  intro Z
  refine (h.objective_le_greatestMaximizer (1/2) Z).trans ?_
  change dim (W ⊓ induced hi x.1) - 1 / 2 * dim x.1 ≤
    dim (W ⊓ induced hi Y) - 1 / 2 * dim Y
  linarith

end B0194
