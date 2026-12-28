module

public import B0175.Statements.Main

@[expose] public section

namespace B0175

open B0080

variable {G : Type*} [Group G]

theorem isResidualChain_comap_mulEquiv {c : ℕ → Subgroup G} (hc : IsResidualChain c)
    (τ : G ≃* G) : IsResidualChain fun j => (c j).comap τ.toMonoidHom := by
  obtain ⟨hn, hf, ha, hi⟩ := hc
  refine ⟨fun j => (hn j).comap _, fun j => ?_, fun i j hij => Subgroup.comap_mono (ha hij), ?_⟩
  · have := hf j
    rw [Subgroup.finiteIndex_iff, Subgroup.index_comap_of_surjective _ τ.surjective]
    exact Subgroup.FiniteIndex.index_ne_zero
  · rw [← Subgroup.comap_iInf, hi]
    ext x
    simp [Subgroup.mem_bot]

theorem index_comap_mulEquiv (N : Subgroup G) (τ : G ≃* G) :
    (N.comap τ.toMonoidHom).index = N.index :=
  Subgroup.index_comap_of_surjective _ τ.surjective

end B0175
