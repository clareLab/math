module

public import B0183.ProP.CosetTransition

@[expose] public section

open B0176

noncomputable section

namespace B0183

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (H : Subgroup G)
  (U : OpenNormalSubgroup G)

def subgroupIntersection : OpenNormalSubgroup H where
  toOpenSubgroup := U.toOpenSubgroup.comap H.subtype continuous_subtype_val
  isNormal' := U.isNormal'.comap H.subtype

def quotientInclusion : GroupQuotient (subgroupIntersection H U) →* GroupQuotient U :=
  QuotientGroup.map _ _ H.subtype (le_refl _)

def cosetRepresentatives {q : ℕ} (e : Fin q ≃ G ⧸ H) (i : Fin q) : GroupQuotient U :=
  QuotientGroup.mk' U.toSubgroup (e i).out

variable {q : ℕ} (e : Fin q ≃ G ⧸ H)

theorem cosetMap_bijective (h : U.toSubgroup ≤ H) :
    Function.Bijective (cosetMap (quotientInclusion H U) (cosetRepresentatives H U e)) := by
  let E := (Equiv.prodCongr e (Equiv.refl (GroupQuotient (subgroupIntersection H U)))).trans
    (Subgroup.quotientEquivProdOfLE h).symm
  have he : cosetMap (quotientInclusion H U) (cosetRepresentatives H U e) = E := by
    funext z
    obtain ⟨i, x⟩ := z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (subgroupIntersection H U).toSubgroup x
    rfl
  rw [he]
  exact E.bijective

variable {U} {V : OpenNormalSubgroup G}

theorem subgroupIntersection_mono (h : U ≤ V) :
    subgroupIntersection H U ≤ subgroupIntersection H V :=
  fun _ hx => h hx

theorem quotientInclusion_comp (h : U ≤ V) (x : GroupQuotient (subgroupIntersection H U)) :
    quotientHom h (quotientInclusion H U x) =
      quotientInclusion H V (quotientHom (subgroupIntersection_mono H h) x) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (subgroupIntersection H U).toSubgroup x
  rfl

variable [IsTopologicalGroup G] [CompactSpace H]
  {R : Type u} [CommRing R]

theorem cosetProjection_compatible (h : U ≤ V) (hV : V.toSubgroup ≤ H) (i j : Fin q)
    (x : completedGroupAlgebra G R) :
    quotientAlgebraMap R (subgroupIntersection_mono H h)
      (cosetProjection (quotientInclusion H U) (cosetRepresentatives H U e) i j (x.val U)) =
      cosetProjection (quotientInclusion H V) (cosetRepresentatives H V e) i j (x.val V) := by
  have he := cosetProjection_map _ _ _ _ (quotientHom h)
    (quotientHom (subgroupIntersection_mono H h))
    (cosetMap_bijective H U e (fun _ hx => hV (h hx))) (cosetMap_bijective H V e hV)
    (quotientInclusion_comp H h) (fun _ => rfl) i j (x.val U)
  rw [← x.property U V h]
  exact he

end B0183
