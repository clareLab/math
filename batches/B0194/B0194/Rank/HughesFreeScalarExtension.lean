module

public import B0194.Rank.CyclicInjectivity

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

variable {G E F U D L : Type*} [Group G] [DivisionRing E] [DivisionRing F]
  [Ring U] [DivisionRing D] [DivisionRing L]

theorem CyclicInvariant.mapRingHom (i : E →+* F)
    {r : SylvesterRank (MonoidAlgebra F G)}
    {H : Subgroup G} {χ : H →* Multiplicative ℤ} (h : CyclicInvariant r χ) :
    CyclicInvariant (r.comap (MonoidAlgebra.mapRingHom G i)) χ := by
  intro C _ _ b T m n A l s e f
  let B := fun g => (A g).map i
  have he (g : G) (a : E) :
      MonoidAlgebra.mapRingHom G i (single g a) = single g (i a) :=
    MonoidAlgebra.map_single _ _ _
  have hx : (cyclicExpansion χ b T A e f).map (MonoidAlgebra.mapRingHom G i) =
      cyclicExpansion χ b T B e f := by
    refine Matrix.ext fun j k => ?_
    simp only [Matrix.map_apply, cyclicExpansion, map_sum, apply_ite, he, map_zero]
    rfl
  have hy : (subgroupSum T A).map (MonoidAlgebra.mapRingHom G i) = subgroupSum T B := by
    refine Matrix.ext fun j k => ?_
    simp only [Matrix.map_apply, subgroupSum, map_sum, he]
    rfl
  rw [SylvesterRank.comap_rank, SylvesterRank.comap_rank, hx, hy]
  exact h C b T m n B l s e f

theorem IsHughesFree.rowRank_mapRingHom (i : E →+* F)
    {φ : MonoidAlgebra E G →+* D} {ψ : MonoidAlgebra F G →+* L}
    (hφ : IsHughesFree E G D φ) (hψ : IsHughesFree F G L ψ) (hl : LocallyIndicable G)
    {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n) :
    rowRank (A.map φ) = rowRank ((A.map (MonoidAlgebra.mapRingHom G i)).map ψ) := by
  have he := rank_eq_of_common_cyclicInvariant (divisionRank D) (divisionRank L)
    φ (ψ.comp (MonoidAlgebra.mapRingHom G i))
    (divisionRank_faithful D) (divisionRank_isUnit D)
    (divisionRank_faithful L) (divisionRank_isUnit L)
    (fun H hn hg => by
      obtain ⟨χ, hp⟩ := hl H hn hg
      exact ⟨χ, hp, hφ.cyclicInvariant φ χ hg hp, (hψ.cyclicInvariant ψ χ hg hp).mapRingHom i⟩) A
  rw [SylvesterRank.rank_eq_rowRank, SylvesterRank.rank_eq_rowRank] at he
  exact Nat.cast_injective (R := ℝ) he

theorem IsHughesFree.tendsto_twistedModel_mapRingHom
    {k K I : Type*} [Field k] [Field K] (i : k →+* K)
    {φ : MonoidAlgebra k G →+* D} {ψ : MonoidAlgebra K G →+* L}
    (hφ : IsHughesFree k G D φ) (hψ : IsHughesFree K G L ψ) (hl : LocallyIndicable G)
    (ω : Ultrafilter I) (d : I → ℕ) (σ : ∀ j, G → Mat K (d j) (d j))
    (hs : IsMatrixModel ω d σ) {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    Tendsto (fun j => (rowRank (twistedModel ψ (σ j)
        (A.map (MonoidAlgebra.mapRingHom G i))) : ℝ) / d j) ω (𝓝 (rowRank (A.map φ) : ℝ)) := by
  rw [hφ.rowRank_mapRingHom i hψ hl A]
  exact hψ.tendsto_twistedModel ψ hl ω d σ hs m n _

end B0194
