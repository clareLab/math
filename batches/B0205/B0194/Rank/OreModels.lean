module

public import B0194.Rank.ModelDomination
public import B0194.Rank.ModelInverse
public import B0194.Rank.OreRank

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u

variable {G k D I : Type*} [Group G] [Field k] [DivisionRing D]
  (φ : MonoidAlgebra k G →+* D)

theorem LeftOre.twisted_limit [UniqueProds G] (ho : LeftOre (MonoidAlgebra k G))
    (hi : Function.Injective φ) (hg : Subfield.closure (Set.range φ) = ⊤)
    (ω : Ultrafilter I) (s : I → ℕ) (σ : ∀ i, G → Mat k (s i) (s i))
    (hs : IsMatrixModel ω s σ) (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n) :
    Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / s i) ω
      (𝓝 (rowRank (A.map φ) : ℝ)) := by
  let : ∀ i, Nonempty (Fin (s i)) := fun i => ⟨⟨0, hs.1 i⟩⟩
  have ht := tendsto_modelHom φ ω σ hs A
  rwa [ho.rank_eq φ hi _ (modelHom_isUnit φ ω σ ho hi hg hs)] at ht

theorem LeftOre.augmentation_iff {G : Type u} [Group G] [UniqueProds G]
    (ψ : MonoidAlgebra k G →+* D) (ho : LeftOre (MonoidAlgebra k G))
    (hi : Function.Injective ψ) (hg : Subfield.closure (Set.range ψ) = ⊤) :
    (∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ rowRank (A.map ψ)) ↔
      DominatesModelLimits k G (fun _ _ A => (rowRank (A.map ψ) : ℝ)) :=
  ⟨fun h => dominatesModelLimits_of_twisted_limit ψ h
    (fun _ => ho.twisted_limit ψ hi hg), fun h _ _ A => h.augmentation_le A⟩

end B0194
