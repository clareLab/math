module

public import B0194.Rank.CyclicRankEquality
public import B0194.Groups.QuotientClass

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)
  {H : Subgroup G} {K : Subgroup H}

def subgroupEquivMap (K : Subgroup H) : K ≃* K.map H.subtype :=
  K.equivMapOfInjective H.subtype Subtype.val_injective

theorem CyclicInvariant.restrict
    {χ : K.map H.subtype →* Multiplicative ℤ} (hc : CyclicInvariant (p.comap φ) χ) :
    CyclicInvariant (p.comap (φ.comp (mapDomainRingHom E H.subtype)))
      (χ.comp (subgroupEquivMap K).toMonoidHom) := by
  intro C _ _ b T m n A l s e f
  let u := subgroupEquivMap K
  have hu (z : K) : u.toEquiv z = u z := rfl
  have hh := hc C b (T.map u.toEquiv.toEmbedding) m n (A ∘ u.symm) l s e f
  have he : (cyclicExpansion (χ.comp u.toMonoidHom) b T A e f).map
      (mapDomainRingHom E H.subtype) =
      cyclicExpansion χ b (T.map u.toEquiv.toEmbedding) (A ∘ u.symm) e f := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, cyclicExpansion, map_sum, Finset.sum_map, apply_ite,
      map_zero, mapDomainRingHom_apply, mapDomain_single, Equiv.toEmbedding_apply,
      hu, Function.comp_apply,
      MulEquiv.symm_apply_apply]
    rfl
  have ha : (subgroupSum T A).map (mapDomainRingHom E H.subtype) =
      subgroupSum (T.map u.toEquiv.toEmbedding) (A ∘ u.symm) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, subgroupSum, map_sum, Finset.sum_map,
      mapDomainRingHom_apply, mapDomain_single, Equiv.toEmbedding_apply,
      hu, Function.comp_apply,
      MulEquiv.symm_apply_apply]
    rfl
  rw [← he, ← ha] at hh
  exact hh

end B0194
