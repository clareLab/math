module

public import B0194.Rank.FiniteImageAugmentation
public import B0194.Rank.CyclicAnalyticRank
public import B0194.Rank.Augmentation

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

universe u v w

variable {G : Type u} [Group G] {E : Type v} [Field E] {U : Type w} [Ring U]

theorem dominatesModelLimits_of_cyclicInvariant (φ : MonoidAlgebra E G →+* U)
    (p : SylvesterRank U) (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    {r : SylvesterRank (MonoidAlgebra E G)}
    (hr : ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ))
    (hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant r χ)
    (ha : ∀ m n (A : Mat (MonoidAlgebra E G) m n), (augRank A : ℝ) ≤ r.rank A) :
    DominatesModelLimits E G (fun _ _ A => r.rank A) := by
  have hl : LocallyIndicable G := by
    intro H hn hg
    obtain ⟨χ, hp, _⟩ := hc H hn hg
    exact ⟨χ, hp⟩
  have hd : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant (p.comap φ) χ := by
    intro H hn hg
    obtain ⟨χ, hp, hh⟩ := hc H hn hg
    refine ⟨χ, hp, ?_⟩
    intro C _ _ b T a c M i j e f
    rw [SylvesterRank.comap_rank, SylvesterRank.comap_rank, ← hr, ← hr]
    exact hh C b T a c M i j e f
  obtain ⟨D, _, ψ, hf, he⟩ := exists_hughesFree_of_cyclicInvariant φ p
    (injective_of_cyclicInvariant φ p hz hu hd) hz hu hd
  have ht := dominatesModelLimits_of_twisted_limit ψ
    (fun m n A => (ha m n A).trans_eq ((hr m n A).trans (he m n A)))
    (fun _ ω d σ hs => hf.tendsto_twistedModel ψ hl ω d σ hs)
  intro I ω d σ hs m n A L hL
  change L ≤ r.rank A
  rw [hr, he]
  exact ht I ω d σ hs m n A L hL

variable {I : Type u} {l : Filter I} [l.NeBot] (P : FiniteQuotientFamily G I)
  (h : P.Growing l) {k : Subfield ℂ}
  (ha : ∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A)

include h ha in
theorem FiniteQuotientFamily.dominatesModelLimits_of_augmentation :
    DominatesModelLimits k G (tauFun k G) := by
  let ω := Ultrafilter.of l
  let φ := (P.regularEmbedding ω ℂ).comp (toComplexHom k G)
  let p := RankUltraproduct.rank ω ℂ P.Q
  have hr (m n) (A : Mat (MonoidAlgebra k G) m n) :
      (tauSylvester k G).rank A = p.rank (A.map φ) :=
    tendsto_nhds_unique
      ((P.regularRank_tendsto_of_augmentation ha h A).mono_left (Ultrafilter.of_le l))
      (P.tendsto_regularEmbedding ω ℂ m n (A.map (toComplex k)))
  refine dominatesModelLimits_of_cyclicInvariant φ p
    (fun _ A => (RankUltraproduct.faithful ω ℂ P.Q A).mp)
    (fun _ A => (RankUltraproduct.isUnit_iff ω ℂ P.Q A).mpr) hr ?_ ha
  intro H hn hg
  obtain ⟨χ, hp⟩ := locallyIndicable_of_augRank_le k ha H hn hg
  exact ⟨χ, hp, cyclicInvariant_tau k H χ⟩

include h ha in
theorem FiniteQuotientFamily.sofic_quotient_bound {Q : Type*} [Group Q] (q : G →* Q)
    (hq : Function.Surjective q) (hs : IsSofic Q)
    {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    tau k (A.map (mapDomain q)) ≤ tau k A :=
  hs.quotient_bound k q hq (P.dominatesModelLimits_of_augmentation h ha) A

end B0194
