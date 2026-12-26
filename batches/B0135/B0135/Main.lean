module

public import B0135.PartitionEntropy.CoinducedEquality

@[expose] public section

namespace B0135

theorem coinduction_sofic_entropy : Statements.CoinductionEntropy := by
  intro G _ _ H c hc hH hind
  exact ⟨fun Z _ _ _ μ _ hact hμ => coinduction_partition_entropy G H c Z μ hact hμ hc hH hind,
    fun A A' _ _ _ _ _ _ _ X μ _ q hX hXinv hμ =>
      coinduction_entropy G H A A' X μ q c hX hXinv hμ hc hH hind⟩

end B0135
