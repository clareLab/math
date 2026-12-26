module

public import B0135.Coinduction.ErgodicUpper
public import B0135.Coinduction.MeasureLower

@[expose] public section

namespace B0135

open MeasureTheory

theorem coinduction_entropy :
    ∀ (G : Type) [Group G] [Countable G] (H : Subgroup G) (A A' : Type) [Fintype A]
      [DecidableEq A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
      [MeasurableSingletonClass A] (X : Set (H → A)) (μ : Measure (H → A))
      [IsProbabilityMeasure μ] (q : A → A') (c : ℕ → Subgroup G),
      IsClosed X → (∀ h : H, shift h '' X ⊆ X) → IsShiftInvariant μ → IsResidualChain c →
      ⨅ j, (H ⊔ c j) = H → H.index = 0 →
      topEntropy (coinducedShift H X) c = topEntropyOn (Γ := H) (fun j => G ⧸ c j) X ∧
      topEntropyOn (Γ := H) (fun j => G ⧸ c j) X = topEntropy X (fun j => (c j).subgroupOf H) ∧
      relMeasureEntropyOn (fun j => G ⧸ c j) (coinducedShiftMeasure H μ) q =
        relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q ∧
      relMeasureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ q ≤
        relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q ∧
      (IsShiftErgodic μ → relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q =
        relMeasureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ q) := by
  intro G _ _ H A A' _ _ _ _ _ _ _ X μ _ q c _ hXinv hμ hc hH hind
  exact ⟨topEntropy_coinducedShift hc.2.1 hXinv, topEntropyOn_eq_topEntropy_subgroupOf H hc X,
    le_antisymm (relMeasureEntropyOn_coinducedShiftMeasure_le hc.2.1 μ hμ q)
      (relMeasureEntropyOn_le_coinducedShiftMeasure hc hH hind μ q),
    relMeasureEntropyOn_subgroupOf_le H hc μ q,
    fun herg => le_antisymm (relMeasureEntropyOn_le_subgroupOf_of_ergodic hc μ hμ herg q)
      (relMeasureEntropyOn_subgroupOf_le H hc μ q)⟩

end B0135
