module

public import B0194.Rank.CenterCut
public import B0194.Rank.CenterInduction
public import B0194.Rank.OrbitSupport

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical

variable {ι G H V : Type*} [Group G] [Group H] [MulAction G V] {f : H →* G}
  (hf : Function.Injective f)

theorem centerTrace_conjugate (t : G) (j : H → G) (hj : Function.Injective j)
    (he : ∀ h, j h = t * f h * t⁻¹) (x : L2 H) :
    centerTrace (l2Extend j hj x) = centerTrace (l2Extend f hf x) := by
  refine ext_inner_left ℂ fun w => ?_
  unfold centerTrace
  rw [← Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right (conjInvariant G).topologicalClosure w
      (l2Extend f hf x), inner_l2Extend_right j hj, inner_l2Extend_right f hf]
  refine congrArg (fun y : L2 H => ⟪y, x⟫_ℂ) (lp.ext (funext fun h => ?_))
  rw [l2Restrict_apply, l2Restrict_apply, he]
  exact centerTrace_invariant w t (f h)

variable {label : ι → V} (C : OrbitCoordinates G label)

theorem OrbitCoordinates.component_orbitEmbedding (a : C.A) (i : C.J a)
    (x : L2 (C.J a × C.H a)) :
    component (C.e ⟨a, i⟩) (rightTranslate (C.t a i)
      (l2Extend _ (orbitEmbedding_injective C.r C.e C.t a) x)) =
    l2Extend (fun h : C.H a => C.t a i * (h : G) * (C.t a i)⁻¹)
      (fun _ _ h => Subtype.ext (mul_left_cancel (mul_right_cancel h))) (component i x) := by
  let t := C.t a i
  let g := fun h : C.H a => t * (h : G) * t⁻¹
  let b := orbitEmbedding C.r C.e C.t a
  refine lp.ext (funext fun s => ?_)
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (mul_left_cancel (mul_right_cancel h))
  change (l2Extend b _ x : ι × G → ℂ) (C.e ⟨a, i⟩, s * t) =
    (l2Extend g hg (component i x) : G → ℂ) s
  by_cases hs : s ∈ Set.range g
  · obtain ⟨h, rfl⟩ := hs
    have he : (C.e ⟨a, i⟩, g h * t) = b (i, h) :=
      Prod.ext rfl (inv_mul_cancel_right _ _)
    rw [he, l2Extend_apply_self]
    exact (l2Extend_apply_self g _ (component i x) h).symm
  · rw [l2Extend_apply_of_not_mem _ _ _ s (fun h he => hs ⟨h, he⟩)]
    apply l2Extend_apply_of_not_mem
    rintro ⟨j, h⟩ he
    have hij : j = i := sigma_mk_injective (C.e.injective (congrArg Prod.fst he))
    subst j
    have hh : t * (h : G) = s * t := congrArg Prod.snd he
    exact hs ⟨h, by unfold g; rw [hh, mul_inv_cancel_right]⟩

variable [Fintype ι] (X : Submodule ℂ (L2 (ι × G)))
  (hc : IsClosed (X : Set (L2 (ι × G)))) (hi : IsRightInvariant X)
  (hs : ∀ v, ∀ x ∈ X, l2Select {p : ι × G | p.2⁻¹ • label p.1 = v} x ∈ X)

include hc hi hs in
theorem OrbitCoordinates.centerDim_eq :
    centerDim X = ∑ a, induceCenter (C.H a).subtype_injective
      (centerDim (fibreSpace _ (orbitEmbedding_injective C.r C.e C.t a) X)) := by
  unfold centerDim centerDimension
  rw [← Equiv.sum_comp C.e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let t := C.t a i
  let b := orbitEmbedding C.r C.e C.t a
  have hb : ∀ x ∈ X, l2Select (Set.range b) x ∈ X := by
    unfold b
    rw [range_orbitEmbedding C.r C.e C.t label C.disjoint C.transport]
    exact hs _
  have he : lp.single 2 (C.e ⟨a, i⟩, (1 : G)) (1 : ℂ) =
      rightTranslate t (l2Extend b (orbitEmbedding_injective C.r C.e C.t a)
        (lp.single 2 (i, (1 : C.H a)) (1 : ℂ))) := by
    rw [l2Extend_single]
    change _ = rightTranslate t (lp.single 2 (C.e ⟨a, i⟩, t * 1) (1 : ℂ))
    rw [rightTranslate_single, mul_one, mul_inv_cancel]
  rw [he, starProjection_commutes _ hi.closure, starProjection_fibreSpace _ _ X hc hb,
    C.component_orbitEmbedding, induceCenter_centerTrace]
  refine Eq.trans (centerTrace_conjugate (C.H a).subtype_injective t _ _ ?_ _) ?_
  · intro h
    rfl
  · congr!

end B0194
