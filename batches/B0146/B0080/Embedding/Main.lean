module

public import B0080.Embedding.Chain
public import B0080.Embedding.Periodic

@[expose] public section

namespace B0080

open GroupApproximation

theorem exists_kazhdan_embedding (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [Group.FG F] :
    ∃ (G : Type) (_ : Group G) (ι : F →* G), Group.FG G ∧ HasKazhdanPropertyT.{0, 0} G ∧
      Function.Injective ι ∧
      ∀ c : ℕ → Subgroup F, IsResidualChain c → (∀ j, ∃ e, (c j).index = p ^ e) →
        ∃ c' : ℕ → Subgroup G, IsResidualChain c' ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
          (∀ j, (c' j).comap ι = c j) ∧ ⨅ j, (ι.range ⊔ c' j) = ι.range := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp (inferInstance : Group.FG F)
  refine ⟨augmentationKernel p (wreathSubgroup S), inferInstance,
    diagonalUnitEmbedding p (wreathSubgroup S) (diagonalEmbedding hS)
      (diagonalEmbedding_mem_commutator hS),
    inferInstance, hasKazhdanPropertyT_augmentationKernel p _,
    diagonalUnitEmbedding_injective p _ _ _ (diagonalEmbedding_injective hS), ?_⟩
  intro c hc hidx
  obtain ⟨L, hL, hidxL, hcomap, hrange⟩ := exists_residualChain hS hp hc hidx
  refine ⟨kernelChain p (wreathSubgroup S) L hL.1,
    ⟨kernelChain_normal p _ L hL.1, fun j => ⟨?_⟩, kernelChain_antitone p _ hL,
      iInf_kernelChain p _ (diagonalEmbedding hS) (diagonalEmbedding_mem_commutator hS)
        (diagonalEmbedding_injective hS) hL hrange⟩,
    index_kernelChain p _ hL hidxL, fun j => ?_, ?_⟩
  · obtain ⟨e, he⟩ := index_kernelChain p _ hL hidxL j
    rw [he]
    exact pow_ne_zero _ hp.ne_zero
  · rw [comap_kernelChain, hcomap]
  · refine le_antisymm (fun g hg => ?_) (le_iInf fun j => le_sup_left)
    exact mem_range_of_forall_mem_sup p _ _ _ hL hrange g (Subgroup.mem_iInf.mp hg)

theorem kazhdan_embedding : Statements.KazhdanEmbedding := by
  intro p hp F _ _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨G, _, ι, hfg, hT, hι, hc⟩ := exists_kazhdan_embedding p F
  exact ⟨G, inferInstance, ι, hfg, hasPropertyT_of_real hT, hι, hc⟩

end B0080
