module

public import B0132.Chains.Kernel
public import B0132.Chains.Periodic

@[expose] public section

namespace B0132

open B0080 GroupApproximation

theorem exists_residualChain_extension (p : ℕ) [Fact p.Prime] (F : Type) [Group F]
    [Group.FG F] :
    ∃ (G : Type) (_ : Group G) (ι : F →* G), Group.FG G ∧ HasPropertyT G ∧
      Function.Injective ι ∧
      ∀ c : ℕ → Subgroup F, IsResidualChain c →
        ∃ c' : ℕ → Subgroup G, IsResidualChain c' ∧ (∀ j, (c' j).comap ι = c j) ∧
          ⨅ j, (ι.range ⊔ c' j) = ι.range ∧
          ∀ j, (∃ e, (c j).index = p ^ e) → ∃ e, (c' j).index = p ^ e := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp (inferInstance : Group.FG F)
  refine ⟨augmentationKernel p (wreathSubgroup S), inferInstance,
    diagonalUnitEmbedding p (wreathSubgroup S) (diagonalEmbedding hS)
      (diagonalEmbedding_mem_commutator hS),
    inferInstance, hasPropertyT_of_real (hasKazhdanPropertyT_augmentationKernel p _),
    diagonalUnitEmbedding_injective p _ _ _ (diagonalEmbedding_injective hS), ?_⟩
  intro c hc
  obtain ⟨L, hL, hidxL, hcomap, hrange⟩ := exists_residualChain_of_finiteIndex hS hp hc
  refine ⟨kernelChain p (wreathSubgroup S) L hL.1,
    ⟨kernelChain_normal p _ L hL.1, finiteIndex_kernelChain p _ hL, kernelChain_antitone p _ hL,
      iInf_kernelChain p _ (diagonalEmbedding hS) (diagonalEmbedding_mem_commutator hS)
        (diagonalEmbedding_injective hS) hL hrange⟩, fun j => ?_, ?_, fun j hj => ?_⟩
  · rw [comap_kernelChain, hcomap]
  · refine le_antisymm (fun g hg => ?_) (le_iInf fun j => le_sup_left)
    exact mem_range_of_forall_mem_sup p _ _ _ hL hrange g (Subgroup.mem_iInf.mp hg)
  · have := hL.1 j
    have := hL.2.1 j
    exact index_ker_reductionHom p _ (L j) (hidxL j hj)

end B0132
