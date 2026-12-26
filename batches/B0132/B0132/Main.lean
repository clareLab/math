module

public import B0132.Chains.Core
public import B0132.Chains.Extension
public import B0132.Rank.Transfer

@[expose] public section

namespace B0132

open B0080

theorem chain_extension : Statements.ChainExtension := by
  intro p hp F _ _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨G, _, ι, hfg, hT, hι, h⟩ := exists_residualChain_extension p F
  exact ⟨G, inferInstance, ι, hfg, hT, hι, h,
    fun c hc => exists_descendingChain_extension ι p hp h hc⟩

theorem kazhdanEmbedding_of_chainExtension (h : Statements.ChainExtension) :
    B0080.Statements.KazhdanEmbedding := by
  intro p hp F _ _
  obtain ⟨G, _, ι, hfg, hT, hι, ha, -⟩ := h p hp F
  refine ⟨G, inferInstance, ι, hfg, hT, hι, fun c hc hidx => ?_⟩
  obtain ⟨c', hc', hcomap, hrange, hidx'⟩ := ha c hc
  exact ⟨c', hc', fun j => hidx' j (hidx j), hcomap, hrange⟩

theorem rank_transfer : RankTransfer :=
  rankTransfer_of_chainExtension chain_extension

theorem convergence_equivalence : ConvergenceEquivalence :=
  convergenceEquivalence_of_rankTransfer rank_transfer

theorem transfer_principle : Statements.TransferPrinciple :=
  transferPrinciple_of_rankTransfer rank_transfer

end B0132
