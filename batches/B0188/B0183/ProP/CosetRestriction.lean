module

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import B0183.ProP.CosetQuotient

@[expose] public section

noncomputable section

namespace B0183

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (H : Subgroup G) (ho : IsOpen (H : Set G)) (ch : SeparatingChain G)

def SeparatingChain.subgroupChain : SeparatingChain H where
  subgroup n := subgroupIntersection H (ch.subgroup n)
  decreasing := fun _ _ h => subgroupIntersection_mono H (ch.decreasing h)
  separates x hx := Subtype.ext (ch.separates x.val hx)

variable [CompactSpace H] [T2Space G]

include ho in
theorem exists_subgroupIntersection_le (W : OpenNormalSubgroup H) :
    ∃ U : OpenNormalSubgroup G, U.toSubgroup ≤ H ∧ subgroupIntersection H U ≤ W := by
  have he : IsOpen (Subtype.val '' (W : Set H) : Set G) :=
    ho.isOpenMap_subtype_val _ W.isOpen
  have hw : IsClosed (Subtype.val '' (W : Set H) : Set G) :=
    (W.toOpenSubgroup.isClosed.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨U, hn⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨hw, he⟩ ⟨1, one_mem W, rfl⟩
  refine ⟨U, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, _, rfl⟩ := hn hx
    exact y.property
  · obtain ⟨y, hy, he⟩ := hn (show x.val ∈ U from hx)
    exact (Subtype.ext he : y = x) ▸ hy

variable {q : ℕ} (e : Fin q ≃ G ⧸ H) {R : Type u} [CommRing R]

include ho in
theorem exists_coset_entry (i j : Fin q) (x : completedGroupAlgebra G R) :
    ∃ y : completedGroupAlgebra H R, ∀ U : OpenNormalSubgroup G, U.toSubgroup ≤ H →
      y.val (subgroupIntersection H U) =
        cosetProjection (quotientInclusion H U) (cosetRepresentatives H U e) i j (x.val U) := by
  choose L hL hW using exists_subgroupIntersection_le H ho
  let Z := fun U => cosetProjection (quotientInclusion H U)
    (cosetRepresentatives H U e) i j (x.val U)
  let Y := fun W => quotientAlgebraMap R (hW W) (Z (L W))
  have hy (W : OpenNormalSubgroup H) (U : OpenNormalSubgroup G) (hu : U ≤ L W) :
      Y W = quotientAlgebraMap R ((subgroupIntersection_mono H hu).trans (hW W)) (Z U) := by
    have hz : quotientAlgebraMap R (subgroupIntersection_mono H hu) (Z U) = Z (L W) :=
      cosetProjection_compatible H e hu (hL W) i j x
    rw [← quotientAlgebraMap_comp (subgroupIntersection_mono H hu) (hW W), hz]
  have hc (W V : OpenNormalSubgroup H) (h : W ≤ V) : quotientAlgebraMap R h (Y W) = Y V := by
    rw [hy W _ (inf_le_left (a := L W) (b := L V)),
      hy V _ (inf_le_right (a := L W) (b := L V)), quotientAlgebraMap_comp]
  refine ⟨⟨Y, hc⟩, fun U hU => ?_⟩
  let W := subgroupIntersection H U
  change Y W = Z U
  rw [hy W (L W ⊓ U) inf_le_left]
  exact cosetProjection_compatible H e inf_le_right hU i j x

end B0183
