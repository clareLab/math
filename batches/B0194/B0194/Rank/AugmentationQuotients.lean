module

public import B0194.Rank.AugmentationExtension

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

universe u

variable {G : Type u} [Group G] {Q : Type*} [Group Q] (k : Subfield ℂ)

theorem tau_quotient_le_of_augmentation
    (ha : ∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A)
    (q : G →* Q) (hq : Function.Surjective q)
    (hs : IsSofic Q ∨ HasUnitaryRankApproximations Q) {m n : ℕ}
    (A : Mat (MonoidAlgebra k G) m n) : tau k (A.map (mapDomain q)) ≤ tau k A := by
  rcases hs with hs | hs
  · exact hs.quotient_bound k q hq (dominatesModelLimits_of_augmentation ha) A
  rw [tau_mapDomain_eq]
  have hl := locallyIndicable_of_augRank_le k ha
  have hd := hl.complex_dominatesModelLimits (fun _ _ => augmentation_le_vnRank_of_tau k ha)
  exact hs.quotient_bound q hq hd (A.map (toComplex k))

theorem augmentation_quotients : Statements.AugmentationQuotients.{u} := by
  intro G _ k ha
  exact ⟨locallyIndicable_of_augRank_le k ha, fun _ _ => augmentation_le_vnRank_of_tau k ha,
    dominatesModelLimits_of_augmentation ha, fun N _ hs _ _ =>
      tau_quotient_le_of_augmentation k ha (QuotientGroup.mk' N)
        (QuotientGroup.mk'_surjective N) hs⟩

end B0194
