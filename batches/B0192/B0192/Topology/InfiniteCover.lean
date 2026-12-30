module

public import B0192.Topology.ManifoldCover

public section

namespace B0192

open Set MulAction

universe u v

variable {X : Type u} [TopologicalSpace X]

theorem PathTransport.finite_of_compact [T1Space X] {B : Type v} (D : PathTransport X B)
    (hp : IsCoveringMap D.projection) [CompactSpace D.TotalSpace] (o : X) : Finite B := by
  let F := D.projection ⁻¹' {o}
  let _ : DiscreteTopology F := (hp o).discreteTopology_fiber
  let _ : CompactSpace F := isCompact_iff_compactSpace.mp
    ((isClosed_singleton.preimage hp.continuous).isCompact)
  let _ : Finite F := finite_of_compact_of_discrete
  let i : B → F := fun b => ⟨⟨o, b⟩, rfl⟩
  exact Finite.of_injective i (fun _ _ h =>
    congrArg PathTransport.TotalSpace.value (congrArg Subtype.val h))

theorem IsThreeManifold.exists_noncompact_cover [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] (h : IsThreeManifold X) (x : X) (L : Subgroup (FundamentalGroup X x))
    (hi : L.index = 0) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X) (e : E), IsCoveringMap p ∧
      p e = x ∧ T2Space E ∧ SecondCountableTopology E ∧ PathConnectedSpace E ∧
      ¬ CompactSpace E ∧ IsThreeManifold E ∧ Nonempty (FundamentalGroup E e ≃* L) := by
  let _ := h.locallyPathConnected
  let _ : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let G := FundamentalGroup X x
  let B := G ⧸ L
  let b : B := ↑(1 : G)
  obtain ⟨D, hd⟩ := PathTransport.exists_of_action (B := B) x
  let e : D.TotalSpace := ⟨x, b⟩
  have hp := D.isCoveringMap (by
    intro y
    obtain ⟨U, hu, hy, _, hc⟩ := h.simplyConnected_neighborhood y univ isOpen_univ (mem_univ _)
    exact ⟨U, hy, hu, hc⟩)
  have hc : PathConnectedSpace D.TotalSpace := by
    apply D.pathConnected_of_transitive x b
    intro c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨g.asHom, (hd g b).trans ?_⟩
    exact congrArg (fun a : G => (↑a : B)) (mul_one g)
  refine ⟨D.TotalSpace, inferInstance, D.projection, e, hp, rfl, t2Space_of_covering hp,
    secondCountable_of_covering hp, hc, ?_, h.of_localHomeomorph hp.isLocalHomeomorph, ?_⟩
  · intro hco
    have hf : L.FiniteIndex :=
      Subgroup.finiteIndex_iff_finite_quotient.mpr (D.finite_of_compact hp x)
    exact hf.index_ne_zero hi
  let _ := hp.fundamentalGroupMulAction x
  have he : stabilizer G (⟨e, rfl⟩ : D.projection ⁻¹' {x}) = L := by
    refine Eq.trans ?_ (stabilizer_quotient L)
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    have hm := D.monodromy hp x g.asHom b
    rw [hd] at hm
    constructor
    · intro hg
      exact congrArg PathTransport.TotalSpace.value
        (hm.symm.trans (congrArg Subtype.val hg))
    intro hg
    exact Subtype.ext (hm.trans (congrArg (PathTransport.TotalSpace.mk x) hg))
  obtain ⟨d⟩ := covering_group_equiv hp e
  exact ⟨d.trans (MulEquiv.subgroupCongr he)⟩

end B0192
