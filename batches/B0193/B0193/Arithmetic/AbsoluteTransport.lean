module

public import B0193.Statements.Main
import Mathlib.Topology.Maps.Proper.Basic

public section

namespace B0193

private theorem finite_inertia_transport {E K Ω : Type} [Field E] [Field K] [Field Ω]
    [Algebra E Ω] [Algebra K Ω] (τ : Ω ≃+* Ω) (g : Ω ≃ₐ[E] Ω) (h : Ω ≃ₐ[K] Ω)
    (ht : ∀ x, h (τ x) = τ (g x)) (hg : g ∈ finiteInertia E Ω) : h ∈ finiteInertia K Ω := by
  obtain ⟨P, hp, hi⟩ := hg
  let e := τ.symm.toIntAlgEquiv.mapIntegralClosure
  refine ⟨P.comap e, hp.comap_bijective e e.bijective, fun x => ?_⟩
  rw [Ideal.mem_comap, map_sub]
  have he : e (h.toRingEquiv.toIntAlgEquiv.mapIntegralClosure x) =
      g.toRingEquiv.toIntAlgEquiv.mapIntegralClosure (e x) := by
    apply Subtype.ext
    change τ.symm (h x) = g (τ.symm x)
    rw [RingEquiv.symm_apply_eq, ← ht, τ.apply_symm_apply]
  rw [he]
  exact hi _

private theorem real_transport {E K Ω : Type} [Field E] [Field K] [Field Ω]
    [Algebra E Ω] [Algebra K Ω] (τ : Ω ≃+* Ω) (g : Ω ≃ₐ[E] Ω) (h : Ω ≃ₐ[K] Ω)
    (ht : ∀ x, h (τ x) = τ (g x)) (hg : g ∈ realConjugations E Ω) :
    h ∈ realConjugations K Ω := by
  obtain ⟨w, hw⟩ := hg
  refine ⟨w.comp τ.symm.toRingHom, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := τ.surjective x
  change w (τ.symm (h (τ y))) = star (w (τ.symm (τ y)))
  rw [ht, τ.symm_apply_apply, τ.symm_apply_apply, hw]

private theorem continuous_transport {E K Ω : Type} [Field E] [Field K] [Field Ω]
    [Algebra E Ω] [Algebra K Ω] [CharZero E] [CharZero K]
    [IsAlgClosure E Ω] [IsAlgClosure K Ω]
    (τ : Ω ≃+* Ω) (f : (Ω ≃ₐ[E] Ω) → (Ω ≃ₐ[K] Ω))
    (hf : ∀ g x, f g (τ x) = τ (g x)) : Continuous f := by
  let G := Ω ≃ₐ[E] Ω
  let D := Ω ≃ₐ[K] Ω
  let : TopologicalSpace Ω := ⊥
  let : DiscreteTopology Ω := ⟨rfl⟩
  let : ContinuousSMul G Ω := continuousSMul_iff_stabilizer_isOpen.mpr
    (fun x => stabilizer_isOpen_of_isIntegral x)
  let : ContinuousSMul D Ω := continuousSMul_iff_stabilizer_isOpen.mpr
    (fun x => stabilizer_isOpen_of_isIntegral x)
  apply continuous_of_isClosed_graph
  have he : Function.graph f = ⋂ x : Ω, {z : G × D | z.2 (τ x) = τ (z.1 x)} := by
    ext z
    rw [Set.mem_iInter]
    change f z.1 = z.2 ↔ ∀ x, z.2 (τ x) = τ (z.1 x)
    refine ⟨fun h x => h ▸ hf z.1 x, fun h => ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := τ.surjective y
    exact (hf _ _).trans (h _).symm
  rw [he]
  refine isClosed_iInter fun x => isClosed_eq ?_ ?_
  · exact continuous_snd.smul (continuous_const (y := τ x))
  · exact (continuous_of_discreteTopology (f := τ)).comp
      (continuous_fst.smul (continuous_const (y := x)))

theorem absolute_transport : Statements.AbsoluteTransport := by
  intro E K Ω _ _ _ _ _ _ _ _ _ τ f hf
  have hi (g : Ω ≃ₐ[E] Ω) (x : Ω) : g (τ.symm x) = τ.symm (f g x) := by
    apply τ.injective
    rw [← hf, τ.apply_symm_apply, τ.apply_symm_apply]
  exact ⟨continuous_transport τ f hf,
    fun g => ⟨finite_inertia_transport τ.symm (f g) g (hi g),
      finite_inertia_transport τ g (f g) (hf g)⟩,
    fun g => ⟨real_transport τ.symm (f g) g (hi g), real_transport τ g (f g) (hf g)⟩⟩

end B0193
