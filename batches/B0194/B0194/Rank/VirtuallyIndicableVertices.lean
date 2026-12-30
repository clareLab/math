module

public import B0194.Rank.AmenableVertices
public import B0194.Rank.FiniteIndexReflection

@[expose] public noncomputable section

namespace B0194

open SemidirectProduct
open scoped Classical

universe u

variable {G K : Type u} [Group G] [Group K]

theorem IsAmenable.of_equiv (e : G ≃* K) (h : IsAmenable G) : IsAmenable K := by
  intro S η hη
  obtain ⟨P, hp, hs⟩ := h (S.image e.symm) η hη
  refine ⟨P.image e, hp.image _, fun s h' => ?_⟩
  have he : (P.image e).image (s * ·) = (P.image (e.symm s * ·)).image e := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => by simp
  rw [he, ← Finset.image_symmDiff _ _ e.injective, Finset.card_image_of_injective _ e.injective,
    Finset.card_image_of_injective _ e.injective]
  exact hs _ (Finset.mem_image_of_mem _ h')

namespace SemidirectExtension

def subgroupEquiv (L : Subgroup G) :
    ((G → Multiplicative ℤ) ⋊[(shift G).comp L.subtype] L) ≃*
      L.comap (rightHom : Extension G →* G) where
  toFun x := ⟨⟨x.left, x.right⟩, x.right.2⟩
  invFun x := ⟨x.1.left, ⟨x.1.right, x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end SemidirectExtension

theorem selectionInduction_of_finiteIndex (L : Subgroup G) [L.FiniteIndex]
    (ha : IsAmenable L) [UniqueProds L] : SelectionInduction G := by
  let f : SemidirectExtension.Extension G →* G := rightHom
  let U := L.comap f
  let e := SemidirectExtension.subgroupEquiv L
  let φ := (SemidirectExtension.shift G).comp L.subtype
  have hu : IsAmenable U := IsAmenable.of_equiv e (ha.semidirect φ)
  have := uniqueProds_semidirect φ
  have hd : RankDenominator U 1 :=
    rankDenominator_isoClosed 1 _ _ e (ha.semidirect φ).integralRanks.denominator
  intro H _ i hi ι _ W t
  apply PPSubspace.selection_induced_semidirect hi W t
  let j : G →* SemidirectExtension.Extension G := SemidirectProduct.inr
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  exact ppClosure_induced_of_finiteIndex U hu hd zero_lt_one (i := j.comp i) (hj.comp hi)

theorem selectionPreserved_of_virtuallyIndicable
    (h : ∃ L : Subgroup G, L.FiniteIndex ∧ IsAmenable L ∧ LocallyIndicable L)
    (H : Subgroup G) : SelectionPreserved H := by
  obtain ⟨L, _, ha, hl⟩ := h
  have := hl.uniqueProds
  intro K _ i hi _ ι _ W t
  exact selectionInduction_of_finiteIndex L ha K i hi ι W t

theorem exists_rankDenominator_of_virtuallyIndicable
    (h : ∃ L : Subgroup G, L.FiniteIndex ∧ IsAmenable L ∧ LocallyIndicable L) :
    ∃ d, 0 < d ∧ RankDenominator G d := by
  obtain ⟨L, _, ha, hl⟩ := h
  exact ⟨1 * L.index, Nat.mul_pos zero_lt_one L.index_pos,
    RankDenominator.of_finiteIndex L (integralRanks_of_amenable_indicable ha hl).denominator⟩

end B0194
