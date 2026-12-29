module

public import B0188.Statements.Auxiliary
public import B0183.ProP.LocalApproximation
public import B0183.ProP.FreeRankLowerBound

@[expose] public section

open B0176 B0183

namespace B0188

universe u v

def ResidualVirtualRank : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    TopologicallyGeneratedByFiniteSet G → TorsionFreeGroup G → VirtuallyFreeByPadicIntegers p G →
    ∀ (k : Type u) [Field k] [CharP k p], HasIntegralApproximation G k

theorem virtualApproximation_of_residualVirtualRank (hr : ResidualVirtualRank.{u, v}) :
    Statements.VirtualApproximation.{u, v} := by
  intro p _ R _ _ _ _ _ _ G _ _ _ _ _ hG hf ht hv a c A
  obtain ⟨d, hl, hu⟩ := rankLimit_of_residual_approximation hG
    (natCast_mem_maximalIdeal p) (hr p G hG hf ht hv) A
  exact ⟨d, hl, fun _ => hu⟩

end B0188
