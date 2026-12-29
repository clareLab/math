module

public import B0062.Statements.Main
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace B0187.Statements

noncomputable section

open Filter Topology

universe u v

def IsRankMetric (k : Type v) [Field k] (G : Type u) [Group G] (d : G → G → ℝ) : Prop :=
  (∀ g h, g ≠ h → 0 < d g h) ∧
  ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (θ : G → (i : ℕ) → GL (Fin (n i)) k),
    (∀ i, 0 < n i) ∧ (∀ i, θ 1 i = 1) ∧
    (∀ g h, Tendsto (fun i => ((((θ (g * h) i : Matrix (Fin (n i)) (Fin (n i)) k) -
      (θ g i : Matrix (Fin (n i)) (Fin (n i)) k) * (θ h i : Matrix (Fin (n i)) (Fin (n i)) k)).rank
        : ℝ) / n i)) ω (𝓝 0)) ∧
    ∀ g h, Tendsto (fun i => ((((θ g i : Matrix (Fin (n i)) (Fin (n i)) k) -
      (θ h i : Matrix (Fin (n i)) (Fin (n i)) k)).rank : ℝ) / n i)) ω (𝓝 (d g h))

end

end B0187.Statements
