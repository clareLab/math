module

public import B0194.Rank.OreModels

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped nonZeroDivisors

universe u

variable {G k D I : Type*} [Group G] [Field k] [DivisionRing D]
  (φ : MonoidAlgebra k G →+* D)

theorem rowRank_map_of_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    {L : Type*} [DivisionRing L] (ψ : L →+* D) (A : Matrix ι κ L) :
    rowRank (A.map ψ) = rowRank A := by
  let e := (Fintype.equivFin ι).symm
  let f := (Fintype.equivFin κ).symm
  rw [← rowRank_submatrix_equiv (A.map ψ) e f, ← rowRank_submatrix_equiv A e f]
  exact rowRank_map_division ψ (A.submatrix e f)

theorem LeftOre.twisted_limit_of_injective [UniqueProds G]
    (ho : LeftOre (MonoidAlgebra k G)) (hi : Function.Injective φ)
    (ω : Ultrafilter I) (s : I → ℕ) (σ : ∀ i, G → Mat k (s i) (s i))
    (hs : IsMatrixModel ω s σ) (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n) :
    Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / s i) ω
      (𝓝 (rowRank (A.map φ) : ℝ)) := by
  let := ho.oreSet.some
  obtain ⟨f, hf⟩ := exists_ore_lift hi
  let R := MonoidAlgebra k G
  let ψ : R →+* OreLocalization R⁰ R := OreLocalization.numeratorRingHom
  have he {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix ι κ R) :
      rowRank (B.map φ) = rowRank (B.map ψ) := by
    have hh : B.map φ = (B.map ψ).map f := Matrix.ext fun i j => (hf (B i j)).symm
    rw [hh, rowRank_map_of_embedding]
  rw [he A]
  refine (ho.twisted_limit ψ numerator_injective closure_numerator ω s σ hs m n A).congr'
    (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [← modelExpansion_map, ← modelExpansion_map, he]

theorem exists_model_rank (ω : Ultrafilter I) (s : I → ℕ) (σ : ∀ i, G → Mat k (s i) (s i))
    (hs : IsMatrixModel ω s σ) :
    ∃ r : SylvesterRank (MonoidAlgebra k G), ∀ m n (A : Mat (MonoidAlgebra k G) m n),
      Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / s i) ω
        (𝓝 (r.rank A)) := by
  let : ∀ i, Nonempty (Fin (s i)) := fun i => ⟨⟨0, hs.1 i⟩⟩
  exact ⟨(RankUltraproduct.rank ω D (fun i => Fin (s i))).comap (modelHom φ ω σ hs),
    fun _ _ A => tendsto_modelHom φ ω σ hs A⟩

end B0194
