module

public import B0080.Embedding.Main
public import B0080.Rank.Subgroup
public import Lueck.Theorem

@[expose] public section

namespace B0080

open Filter Topology Lueck

theorem isResidualChain_term {G : Type*} [Group G] (c : ResidualChain G) :
    IsResidualChain c.term :=
  ⟨c.normal, c.finiteIndex, c.antitone, c.iInf_eq_bot⟩

theorem normalizedRank_map_chain {p r a b : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (ι : FreeGroup (Fin r) →* G)
    (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r))))
    (c : ResidualChain (FreeGroup (Fin r))) (d : ℕ → Subgroup G) (hd : IsResidualChain d)
    (hc : ∀ j, (d j).comap ι = c.term j) (j : ℕ) :
    normalizedRank (M.map fun x => x.mapDomain ι) (d j) = b - normalizedNullity M (c.term j) := by
  have := hd.1 j
  have := hd.2.1 j
  rw [normalizedRank_map, hc j, normalizedRank_eq_sub, Fintype.card_fin]

theorem rank_depends_on_chain : Statements.RankDependsOnChain := by
  intro p _
  have : CharP (ZMod p) (Setting.ofPrime p).p := ZMod.charP p
  obtain ⟨r, a, b, M, ⟨c₁, L, h₁, p₁, -, terms⟩, ⟨c₂, h₂, p₂⟩, -⟩ :=
    (Setting.ofPrime p).exists_counterexample (ZMod p)
  obtain ⟨G, _, ι, hfg, hT, -, hchain⟩ := kazhdan_embedding p Fact.out (FreeGroup (Fin r))
  obtain ⟨d₁, hd₁, hi₁, hc₁, -⟩ := hchain c₁.term (isResidualChain_term c₁) p₁
  obtain ⟨d₂, hd₂, hi₂, hc₂, -⟩ := hchain c₂.term (isResidualChain_term c₂) p₂
  refine ⟨G, inferInstance, a, b, M.map fun x => x.mapDomain ι, d₂, d₁, hfg, hT, hd₂, hd₁, hi₂,
    hi₁, ?_, fun j => ?_, b - L, ?_⟩
  · rw [funext (normalizedRank_map_chain ι M c₂ d₂ hd₂ hc₂)]
    simpa using h₂.const_sub (b : ℝ)
  · rw [normalizedRank_map_chain ι M c₁ d₁ hd₁ hc₁]
    linarith [terms j]
  · rw [funext (normalizedRank_map_chain ι M c₁ d₁ hd₁ hc₁)]
    exact h₁.const_sub (b : ℝ)

end B0080
