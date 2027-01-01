module

public import B0194.Rank.EquivalentModels

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u

variable {G : Type u} {k D I : Type*} [Group G] [Field k] [DivisionRing D]
  (φ : MonoidAlgebra k G →+* D)

theorem tendsto_twistedModel_of_invertible (ω : Ultrafilter I) (d : I → ℕ)
    (ht : ∀ ρ : ∀ i, G → Mat k (d i) (d i), IsMatrixModel ω d ρ →
      (∀ i g, IsUnit (ρ i g)) → ∀ m n (A : Mat (MonoidAlgebra k G) m n),
        Tendsto (fun i => (rowRank (twistedModel φ (ρ i) A) : ℝ) / d i) ω
          (𝓝 (rowRank (A.map φ) : ℝ)))
    (σ : ∀ i, G → Mat k (d i) (d i)) (hs : IsMatrixModel ω d σ)
    (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n) :
    Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / d i) ω
      (𝓝 (rowRank (A.map φ) : ℝ)) := by
  let : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hs.1 i⟩⟩
  obtain ⟨ρ, hr, hu, he⟩ := hs.invertible_approximation
  have hh := tendsto_nhds_unique (ht ρ hr hu m n A) (tendsto_modelHom φ ω ρ hr A)
  rw [modelHom_eq_of_rank_sub φ hs hr he] at hh
  rw [hh]
  exact tendsto_modelHom φ ω σ hs A

theorem augmentation_iff_of_invertible
    (ht : ∀ (I : Type u) (ω : Ultrafilter I) (d : I → ℕ)
      (ρ : ∀ i, G → Mat k (d i) (d i)), IsMatrixModel ω d ρ →
      (∀ i g, IsUnit (ρ i g)) → ∀ m n (A : Mat (MonoidAlgebra k G) m n),
        Tendsto (fun i => (rowRank (twistedModel φ (ρ i) A) : ℝ) / d i) ω
          (𝓝 (rowRank (A.map φ) : ℝ))) :
    (∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ rowRank (A.map φ)) ↔
      DominatesModelLimits k G (fun _ _ A => rowRank (A.map φ)) :=
  ⟨fun h => dominatesModelLimits_of_twisted_limit φ h fun I ω d =>
    tendsto_twistedModel_of_invertible φ ω d (ht I ω d), fun h _ _ A => h.augmentation_le A⟩

end B0194
