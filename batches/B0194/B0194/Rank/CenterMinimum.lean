module

public import B0194.Rank.FiniteEdgeRankGroup

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix
open scoped InnerProductSpace Classical

variable {ι κ G : Type*} [Group G] [Fintype ι] [Fintype κ]

theorem centerDim_of_minimum (T : L2 (κ × G) →L[ℂ] L2 (ι × G))
    (ht : CommutesWithRightTranslations T) (D : InvariantSubspace κ G)
    (Y : InvariantSubspace ι G) (hm : ∀ x ∈ D.1, T x ∈ Y.1)
    (he : vnDim T.range = (Fintype.card κ : ℝ) - vnDim D.1 + vnDim Y.1) :
    centerDim T.range = Fintype.card κ • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) -
      centerDim D.1 + centerDim Y.1 := by
  let K : InvariantSubspace κ G :=
    ⟨T.ker, T.isClosed_ker, fun g x hx => by
      change T x = 0 at hx
      change T (rightTranslate g x) = 0
      rw [ht, hx, map_zero]⟩
  let Z := mapInv T ht D
  have hz : Z ≤ Y := (mapInv_le_iff T ht).mpr hm
  have hz' : dim Z = vnDim (D.1.map T.toLinearMap) := vnDim_closure _
  have ha := vnDim_range_add_vnDim_ker T ht
  have hb := vnDim_map_add_vnDim_ker_inf T ht D.1 D.2.1 D.2.2
  have hc := vnDim_mono (show T.ker ⊓ D.1 ≤ T.ker from inf_le_left)
  have hy : Z = Y := by
    apply eq_of_le_of_dim_le _ _ hz
    change vnDim Y.1 ≤ dim Z
    linarith
  have hk : T.ker ≤ D.1 := by
    have hh : K ⊓ D = K := by
      apply eq_of_le_of_dim_le _ _ inf_le_left
      rw [dim, dim, val_inf]
      change vnDim T.ker ≤ vnDim (T.ker ⊓ D.1)
      rw [hy] at hz'
      unfold dim at hz'
      linarith
    exact (inf_eq_left.mp hh : K ≤ D)
  rw [centerDim_restrict T ht _ D.2.1 D.2.2 hk, ← hy]
  rw [show Z.1 = (D.1.map T.toLinearMap).topologicalClosure from rfl, centerDim_closure]

variable {L : AddSubgroup (L2 G)} {H : Subgroup G}

theorem ContainsCenterRanks.matrix (h : ContainsCenterRanks L H)
    (A : Matrix ι κ (MonoidAlgebra ℂ H)) :
    induceCenter H.subtype_injective (centerRank A) ∈ L := by
  rw [← centerRank_reindex_rows A (Fintype.equivFin _).symm,
    ← centerRank_reindex _ (Fintype.equivFin _).symm]
  exact h _ _ _

theorem ContainsCenterRanks.projected (h : ContainsCenterRanks L H)
    (h1 : centerTrace (lp.single 2 (1 : G) (1 : ℂ)) ∈ L)
    {X : InvariantSubspace κ H} (hx : IsPP X) :
    induceCenter H.subtype_injective (centerDim X.1) ∈ L := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hx
  let Y := projectedKernel A B
  have ht := h.matrix (fromCols A B)
  rw [centerRank_fromCols, map_add] at ht
  have hh : induceCenter H.subtype_injective (centerDim Y.1ᗮ) ∈ L := by
    have he := ContinuousLinearMap.ext (starProjection_eq_of_eq
      (Submodule.isClosed_orthogonal Y.1).submodule_topologicalClosure_eq)
    rw [centerDim, he]
    simpa only [add_sub_cancel_right] using L.sub_mem ht (h.matrix B)
  have he := congrArg (induceCenter H.subtype_injective)
    (centerDim_orthogonal Y.1 Y.2.1)
  let : DecidableEq H := Classical.typeDecidableEq H
  rw [map_add, map_nsmul, induceCenter_centerTrace, l2Extend_single, map_one] at he
  change induceCenter H.subtype_injective (centerDim Y.1) ∈ L
  rw [eq_sub_of_add_eq' he]
  exact L.sub_mem (L.nsmul_mem h1 _) hh

theorem OrbitCoordinates.centerDim_assemble {V : Type*} [MulAction G V]
    {label : ι → V} (C : OrbitCoordinates G label) (W : C.Family)
    (h1 : centerTrace (lp.single 2 (1 : G) (1 : ℂ)) ∈ L)
    (hc : ∀ a, ContainsCenterRanks L (C.H a)) (hw : ∀ a, IsPP (W a)) :
    centerDim (C.assemble W).1 ∈ L := by
  rw [C.centerDim_eq _ (C.assemble W).2.1 (C.assemble W).2.2 (C.select_mem W)]
  refine L.sum_mem fun a _ => ?_
  unfold assemble
  rw [fibreSpace_orbitSum _ _ _ W label C.disjoint C.transport]
  exact (hc a).projected h1 (hw a)

end B0194
