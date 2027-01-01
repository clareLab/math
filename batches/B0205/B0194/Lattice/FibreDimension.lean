module

public import B0194.Rank.Cut
public import B0194.Rank.Subgroup

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical

section Restriction

variable {α β : Type*} (f : β → α) (hf : Function.Injective f)

theorem l2Extend_l2Restrict (x : L2 α) :
    l2Extend f hf (l2Restrict f hf x) = l2Select (Set.range f) x := by
  refine lp.ext (funext fun p => ?_)
  rw [l2Select_apply]
  by_cases hp : p ∈ Set.range f
  · rw [Set.indicator_of_mem hp]
    obtain ⟨b, rfl⟩ := hp
    rw [l2Extend_apply_self, l2Restrict_apply]
  · rw [Set.indicator_of_notMem hp]
    exact l2Extend_apply_of_not_mem _ _ _ _ fun b hb => hp ⟨b, hb⟩

def fibreSpace (X : Submodule ℂ (L2 α)) : Submodule ℂ (L2 β) :=
  X.comap (l2Extend f hf : L2 β →ₗ[ℂ] L2 α)

theorem isClosed_fibreSpace (X : Submodule ℂ (L2 α)) (hc : IsClosed (X : Set (L2 α))) :
    IsClosed (fibreSpace f hf X : Set (L2 β)) :=
  hc.preimage (l2Extend f hf).continuous

theorem mem_fibreSpace_iff (X : Submodule ℂ (L2 α))
    (hs : ∀ x ∈ X, l2Select (Set.range f) x ∈ X) (v : L2 β) :
    v ∈ fibreSpace f hf X ↔ ∃ x ∈ X, l2Restrict f hf x = v := by
  constructor
  · intro hv
    exact ⟨l2Extend f hf v, hv, l2Restrict_l2Extend _ _ _⟩
  · rintro ⟨x, hx, rfl⟩
    change l2Extend f hf (l2Restrict f hf x) ∈ X
    rw [l2Extend_l2Restrict]
    exact hs _ hx

theorem starProjection_fibreSpace (X : Submodule ℂ (L2 α)) (hc : IsClosed (X : Set (L2 α)))
    (hs : ∀ x ∈ X, l2Select (Set.range f) x ∈ X) (v : L2 β) :
    X.topologicalClosure.starProjection (l2Extend f hf v) =
      l2Extend f hf ((fibreSpace f hf X).topologicalClosure.starProjection v) := by
  have : CompleteSpace X := hc.completeSpace_coe
  have hfc := isClosed_fibreSpace f hf X hc
  have : CompleteSpace (fibreSpace f hf X) := hfc.completeSpace_coe
  rw [starProjection_eq_of_eq (IsClosed.submodule_topologicalClosure_eq hc),
    starProjection_eq_of_eq (IsClosed.submodule_topologicalClosure_eq hfc)]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (fibreSpace f hf X).starProjection_apply_mem _
  · intro w hw
    rw [← map_sub, l2Extend, ContinuousLinearMap.adjoint_inner_left]
    exact (fibreSpace f hf X).starProjection_inner_eq_zero _ _
      ((mem_fibreSpace_iff f hf X hs _).mpr ⟨w, hw, rfl⟩)

end Restriction

variable {G H ι κ : Type*} [Group G] [Group H]

theorem isRightInvariant_fibreSpace (f : κ × H → ι × G) (hf : Function.Injective f)
    (X : Submodule ℂ (L2 (ι × G))) (hi : IsRightInvariant X)
    (hs : ∀ x ∈ X, l2Select (Set.range f) x ∈ X) (φ : H →* G)
    (he : ∀ p h, f (p.1, p.2 * h) = ((f p).1, (f p).2 * φ h)) :
    IsRightInvariant (fibreSpace f hf X) := by
  intro h v hv
  obtain ⟨x, hx, rfl⟩ := (mem_fibreSpace_iff f hf X hs v).mp hv
  refine (mem_fibreSpace_iff f hf X hs _).mpr ⟨_, hi (φ h) x hx, lp.ext (funext fun p => ?_)⟩
  rw [l2Restrict_apply, rightTranslate_apply, rightTranslate_apply, l2Restrict_apply, he]

theorem vnDim_eq_sum_fibreSpace {A : Type*} [Fintype A] {J : A → Type*}
    [∀ a, Fintype (J a)] {K : A → Type*} [∀ a, Group (K a)] [Fintype ι]
    (X : Submodule ℂ (L2 (ι × G))) (hi : IsRightInvariant X)
    (hc : IsClosed (X : Set (L2 (ι × G))))
    (f : ∀ a, J a × K a → ι × G) (hf : ∀ a, Function.Injective (f a))
    (hs : ∀ a, ∀ x ∈ X, l2Select (Set.range (f a)) x ∈ X)
    (e : (Σ a, J a) ≃ ι) (he : ∀ a i, (f a (i, 1)).1 = e ⟨a, i⟩) :
    vnDim X = ∑ a, vnDim (fibreSpace (f a) (hf a) X) := by
  rw [vnDim_eq_sum, ← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vnDim_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← norm_l2Extend (f a) (hf a), ← starProjection_fibreSpace _ _ X hc (hs a),
    l2Extend_single]
  have h := norm_starProjection_single_eq X.topologicalClosure hi.closure
    (f a (i, 1)).1 (f a (i, 1)).2
  rw [Prod.mk.eta, he] at h
  rw [h]

end B0194
