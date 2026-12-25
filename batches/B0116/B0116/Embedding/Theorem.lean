module

public import B0116.Embedding.Construction

@[expose] public section

namespace B0116

open MeasureTheory

theorem conditionalEntropyHadamardEmbedding :
    Statements.ConditionalEntropyHadamardEmbedding := by
  intro hH
  obtain ⟨C, hC0, hC⟩ := B0039.exists_entropyEnergyComparison hH
  have htab : ∀ n, ∃ (Y : B0039.HadamardSpace) (g : (Fin (wordCount n) → Fin (n + 1)) → Y),
      ∀ x y, (max 1 (4 * C))⁻¹ * (typeEntropyBits x y / wordCount n) - stageError n ≤
        dist (g x) (g y) ^ 2 ∧
        dist (g x) (g y) ^ 2 ≤ typeEntropyBits x y / wordCount n + stageError n :=
    fun n => exists_word_table hC0 hC (wordCount_pos n)
  choose Y g hg using htab
  refine ⟨max 1 (4 * C), le_max_left _ _, lawFunction Y g, fun Ω _ μ _ => ?_⟩
  refine ⟨⟨Ultralimit (basePoint μ Y g)⟩, embedding μ Y g hg, ?_, ?_, ?_⟩
  · intro p q hp hq hfp hfq
    exact embedding_bounds μ Y g hg ⟨hp, hfp⟩ ⟨hq, hfq⟩
  · intro p q hp hq hfp hfq
    exact dist_sq_eq_lawFunction μ Y g hg ⟨hp, hfp⟩ ⟨hq, hfq⟩
  · intro Γ _ _ hpres
    have hmeas : ∀ γ : Γ, Measurable fun ω : Ω => γ • ω := fun γ => (hpres γ).measurable
    exact ⟨embeddingAction μ Y g hmeas hpres, fun γ p hp hfp =>
      embeddingAction_apply μ Y g hg hmeas hpres ⟨hp, hfp⟩ γ⟩

end B0116
