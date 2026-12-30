module

public import B0194.Rank.DivisionApproximation
public import B0194.Rank.OreHughesFree

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u

variable {G E I : Type u} [Group G] [DivisionRing E] {l : Filter I} [l.NeBot]

theorem FiniteQuotientFamily.abelianImages_of_amenable (P : FiniteQuotientFamily G I)
    (h : P.Growing l) (ha : IsAmenable G) :
    LocallyIndicable G ∧ UniqueHughesFree E G ∧
    ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
      ∀ (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
        Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) l
          (𝓝 (rowRank (A.map φ) : ℝ)) := by
  have hi := P.locallyIndicable h
  have : UniqueProds G := hi.uniqueProds
  exact ⟨hi, ha.uniqueHughesFree, fun _ _ φ hf _ _ A =>
    P.regularRank_division_limit (P.markedConvergence h) ha φ hf.1 A⟩

theorem FiniteQuotientFamily.vnRank_eq_division_rank (P : FiniteQuotientFamily G I)
    (h : P.Growing l) (ha : IsAmenable G)
    {D : Type*} [DivisionRing D] (φ : MonoidAlgebra ℂ G →+* D) (hf : Function.Injective φ)
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    vnRank A = rowRank (A.map φ) :=
  tendsto_nhds_unique (P.regularRank_tendsto_of_amenable h ha A)
    (P.regularRank_division_limit (P.markedConvergence h) ha φ hf A)

end B0194
