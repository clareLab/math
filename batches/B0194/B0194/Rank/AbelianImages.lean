module

public import B0194.Rank.HughesFreeClosure

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

universe u

variable {G I : Type u} [Group G]

theorem FiniteQuotientFamily.exists_hughesFree_limit
    (P : FiniteQuotientFamily G I) (ω : Ultrafilter I) (h : P.Growing ω)
    (E : Type u) [DivisionRing E] :
    LocallyIndicable G ∧ ∃ (D : Type u) (_ : DivisionRing D) (ψ : MonoidAlgebra E G →+* D),
      IsHughesFree E G D ψ ∧ ∀ m n (A : Mat (MonoidAlgebra E G) m n),
        Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) ω
          (𝓝 (rowRank (A.map ψ) : ℝ)) := by
  obtain ⟨r, hr, hc⟩ := P.exists_invariant_regular_limit ω h E
  let p := RankUltraproduct.rank ω E P.Q
  let φ := P.regularEmbedding ω E
  have he (m n) (B : Mat (MonoidAlgebra E G) m n) : r.rank B = (p.comap φ).rank B :=
    tendsto_nhds_unique (hr m n B) (P.tendsto_regularEmbedding ω E m n B)
  constructor
  · intro H hn hg
    obtain ⟨χ, hp, _⟩ := hc H hn hg
    exact ⟨χ, hp⟩
  have hh : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant (p.comap φ) χ := by
    intro H hn hg
    obtain ⟨χ, hp, ht⟩ := hc H hn hg
    refine ⟨χ, hp, ?_⟩
    intro C _ _ b T a c M i j e f
    rw [← he, ← he]
    exact ht C b T a c M i j e f
  obtain ⟨D, _, ψ, hf, hs⟩ := exists_hughesFree_of_cyclicInvariant φ p
    (P.regularEmbedding_injective ω E h)
    (fun _ B => (RankUltraproduct.faithful ω E P.Q B).mp)
    (fun _ B => (RankUltraproduct.isUnit_iff ω E P.Q B).mpr) hh
  refine ⟨D, inferInstance, ψ, hf, fun m n A => ?_⟩
  rw [← hs]
  exact P.tendsto_regularEmbedding ω E m n A

theorem abelian_images : Statements.AbelianImages.{u} := by
  intro G E I _ _ l _ P h
  have hw (ω : Ultrafilter I) (hω : (ω : Filter I) ≤ l) : P.Growing ω :=
    fun H hn hg => (h H hn hg).mono_left hω
  obtain ⟨hl, D, _, ψ, hf, _⟩ :=
    P.exists_hughesFree_limit (Ultrafilter.of l) (hw _ (Ultrafilter.of_le l)) E
  refine ⟨hl, ⟨⟨D, inferInstance, ψ, hf⟩, fun _ _ _ _ _ _ h₁ h₂ =>
    h₁.unique_equiv h₂ hl⟩, ?_⟩
  intro F _ φ hφ m n A
  rw [Filter.tendsto_iff_ultrafilter]
  intro ω hω
  obtain ⟨_, L, _, ρ, hρ, ht⟩ := P.exists_hughesFree_limit ω (hw ω hω) E
  have he := (rowRank_eq_iff_unique_equiv φ ρ hφ.2.1 hρ.2.1).mpr
    (hφ.unique_equiv hρ hl) m n A
  rw [he]
  exact ht m n A

end B0194
