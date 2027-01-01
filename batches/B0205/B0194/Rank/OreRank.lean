module

public import B0194.Rank.RegularEmbedding
public import B0194.Rank.OreHughesFree

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra OreLocalization
open scoped Classical nonZeroDivisors

variable {R S D : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R] [Ring S] [DivisionRing D]

theorem LeftOre.rank_eq (ho : LeftOre R) (φ : R →+* D) (hi : Function.Injective φ)
    (ψ : R →+* S) (hu : ∀ x, x ≠ 0 → IsUnit (ψ x)) (s : SylvesterRank S)
    {m n : ℕ} (A : Mat R m n) : s.rank (A.map ψ) = rowRank (A.map φ) := by
  let := ho.oreSet.some
  obtain ⟨f, hf⟩ := exists_ore_lift hi
  let u : R⁰ →* Sˣ :=
    { toFun := fun x => (hu x.val (mem_nonZeroDivisors_iff_ne_zero.mp x.property)).unit
      map_one' := Units.ext (map_one ψ)
      map_mul' := fun x y => Units.ext (map_mul ψ x.val y.val) }
  let g := universalHom ψ u (fun _ => rfl)
  have hg (x : R) : g (numeratorRingHom x) = ψ x := universalHom_commutes _ _ _
  let B : Mat (OreLocalization R⁰ R) m n := A.map numeratorRingHom
  have he : B.map g = A.map ψ := Matrix.ext fun i j => hg (A i j)
  have he' : B.map f = A.map φ := Matrix.ext fun i j => hf (A i j)
  rw [← he, ← he', ← SylvesterRank.comap_rank, SylvesterRank.rank_eq_rowRank]
  let r := representationRank (Matrix.scalar (Fin 1) : D →+* Matrix (Fin 1) (Fin 1) D)
  exact ((r.comap f).rank_eq_rowRank B).symm.trans (r.rank_eq_rowRank _)

universe u

variable {G E I : Type u} [Group G] [DivisionRing E]

theorem FiniteQuotientFamily.ore_limit (P : FiniteQuotientFamily G I) {l : Filter I}
    (h : P.Growing l) (ho : LeftOre (MonoidAlgebra E G))
    (φ : MonoidAlgebra E G →+* D) (hi : Function.Injective φ)
    {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n) :
    Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) l
      (𝓝 (rowRank (A.map φ) : ℝ)) := by
  rw [Filter.tendsto_iff_ultrafilter]
  intro ω hω
  have hw : P.Growing ω := fun H hn hg => (h H hn hg).mono_left hω
  have : UniqueProds G := (P.locallyIndicable hw).uniqueProds
  have ht := P.tendsto_regularEmbedding ω E m n A
  rwa [ho.rank_eq φ hi _ (P.isUnit_regularEmbedding ω E hw)] at ht

end B0194
