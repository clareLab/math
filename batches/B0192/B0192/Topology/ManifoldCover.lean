module

public import B0192.Topology.SubgroupCover
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex

public section

namespace B0192

open Topology Set

universe u

variable {M : Type u} [TopologicalSpace M]

theorem simplyConnected_halfSpace_neighborhood
    (U : Set {y : Fin 3 → ℝ // 0 ≤ y 0}) (hu : IsOpen U) (x) (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsSimplyConnected V := by
  let S := {y : Fin 3 → ℝ | 0 ≤ y 0}
  have hs : Convex ℝ S := by
    intro a ha b hb r s hr ht _
    exact add_nonneg (mul_nonneg hr ha) (mul_nonneg ht hb)
  obtain ⟨O, ho, he⟩ := isOpen_induced_iff.mp hu
  have hx' : x.val ∈ O := show x ∈ Subtype.val ⁻¹' O by rwa [he]
  obtain ⟨r, hr, hro⟩ := Metric.isOpen_iff.mp ho x.val hx'
  let V := (Subtype.val : S → Fin 3 → ℝ) ⁻¹' Metric.ball x.val r
  refine ⟨V, Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hr,
    fun v hv => ?_, ?_⟩
  · rw [← he]
    exact hro hv
  apply IsEmbedding.subtypeVal.isSimplyConnected_image.mp
  have hv : (Subtype.val : S → Fin 3 → ℝ) '' V = Metric.ball x.val r ∩ S := by
    rw [show V = Subtype.val ⁻¹' Metric.ball x.val r from rfl, image_preimage_eq_inter_range,
      Subtype.range_coe]
  rw [hv]
  have := ((convex_ball x.val r).inter hs).contractibleSpace
    ⟨x.val, Metric.mem_ball_self hr, x.2⟩
  exact inferInstanceAs (SimplyConnectedSpace (Metric.ball x.val r ∩ S : Set (Fin 3 → ℝ)))

theorem IsThreeManifold.simplyConnected_neighborhood (h : IsThreeManifold M)
    (x : M) (W : Set M) (hw : IsOpen W) (hx : x ∈ W) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ IsSimplyConnected V := by
  obtain ⟨U, O, hu, hx', ho, ⟨e⟩⟩ := h x
  let f := (Subtype.val : O → {y : Fin 3 → ℝ // 0 ≤ y 0}) ∘ e
  have hf : IsOpenEmbedding f := ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  let A := (Subtype.val : U → M) ⁻¹' W
  let a : U := ⟨x, hx'⟩
  obtain ⟨B, hb, ha, hB, hs⟩ := simplyConnected_halfSpace_neighborhood (f '' A)
    (hf.isOpenMap _ (hw.preimage continuous_subtype_val)) (f a) ⟨a, hx, rfl⟩
  let V := f ⁻¹' B
  refine ⟨Subtype.val '' V, hu.isOpenMap_subtype_val V (hb.preimage hf.continuous),
    ⟨a, ha, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hf.injective.mem_set_image).mp (hB hy)
  apply IsEmbedding.subtypeVal.isSimplyConnected_image.mpr
  apply hf.isEmbedding.isSimplyConnected_image.mp
  rwa [show f '' V = B from image_preimage_eq_of_subset (hB.trans (image_subset_range _ _))]

theorem IsThreeManifold.locallyPathConnected (h : IsThreeManifold M) :
    LocallyPathConnectedSpace M := by
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro s hs
  obtain ⟨U, hus, hu, hx⟩ := mem_nhds_iff.mp hs
  obtain ⟨V, hv, hV, hsub, hc⟩ := h.simplyConnected_neighborhood x U hu hx
  exact ⟨V, hv.mem_nhds hV, hc.isPathConnected, hsub.trans hus⟩

theorem IsThreeManifold.exists_cover [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (h : IsThreeManifold M) (x : M) (L : Subgroup (FundamentalGroup M x)) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → M) (e : E), IsCoveringMap p ∧
      p e = x ∧ T2Space E ∧ SecondCountableTopology E ∧ PathConnectedSpace E ∧
      IsThreeManifold E ∧ Nonempty (FundamentalGroup E e ≃* L) := by
  let _ := h.locallyPathConnected
  let _ : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have ho (y : M) : ∃ U : Set M, y ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U := by
    obtain ⟨U, hu, hy, _, hc⟩ := h.simplyConnected_neighborhood y univ isOpen_univ (mem_univ _)
    exact ⟨U, hy, hu, hc⟩
  obtain ⟨E, t, p, e, hp, he, hc, hL⟩ := exists_subgroup_cover ho x L
  let _ := t
  let _ := hc
  exact ⟨E, t, p, e, hp, he, t2Space_of_covering hp, secondCountable_of_covering hp, hc,
    h.of_localHomeomorph hp.isLocalHomeomorph, hL⟩

end B0192
