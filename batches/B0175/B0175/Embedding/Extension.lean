module

public import B0175.Embedding.Automorphism
public import B0175.Statements.Main

public section

namespace B0175

open B0080

theorem automorphism_extension : Statements.AutomorphismExtension := by
  intro p hp F _ S hS
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨augmentationKernel p (wreathSubgroup S), inferInstance,
    diagonalUnitEmbedding p (wreathSubgroup S) (diagonalEmbedding hS)
      (diagonalEmbedding_mem_commutator hS),
    inferInstance, hasPropertyT_of_real (hasKazhdanPropertyT_augmentationKernel p _),
    diagonalUnitEmbedding_injective p _ _ _ (diagonalEmbedding_injective hS), ?_, ?_⟩
  · intro τ hτ
    have hτ' : ∀ s ∈ S, ∃ k, τ.symm s = k * s * k⁻¹ := by
      intro s hs
      obtain ⟨k, hk⟩ := hτ s hs
      refine ⟨τ.symm k⁻¹, ?_⟩
      apply τ.injective
      simp only [MulEquiv.apply_symm_apply, map_mul, map_inv]
      rw [hk]
      group
    exact ⟨kernelAutomorphism p _ (embeddingAutomorphism hS hτ hτ'),
      kernelAutomorphism_diagonalUnitEmbedding p _ _ _ _ τ
        (embeddingAutomorphism_embedding hS hτ hτ')⟩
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

end B0175
