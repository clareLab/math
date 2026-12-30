module

public import B0194.Rank.DiscreteDimension
public import B0194.Rank.VertexTwist

@[expose] public noncomputable section

namespace B0194

theorem HasDenseFiniteSupport.fibre {α β : Type*} (f : β → α) (hf : Function.Injective f)
    {X : Submodule ℂ (L2 α)} (hx : HasDenseFiniteSupport X)
    (hs : ∀ x ∈ X, l2Select (Set.range f) x ∈ X) :
    HasDenseFiniteSupport (fibreSpace f hf X) := by
  intro Y hc hy v hv
  obtain ⟨x, h, rfl⟩ := (mem_fibreSpace_iff f hf X hs v).mp hv
  have he : X ≤ Y.comap (l2Restrict f hf).toLinearMap := by
    refine hx _ (hc.preimage (l2Restrict f hf).continuous) fun z hz hz' => ?_
    apply hy _ ((mem_fibreSpace_iff f hf X hs _).mpr ⟨z, hz, rfl⟩)
    exact hz'.preimage hf.injOn
  exact he h

variable {ι G V : Type*} [Group G] [MulAction G V] [Fintype ι] {d : ℕ}

theorem vnDim_denominator_of_orbits (label : ι → V) (hp : 0 < d)
    (hd : ∀ i, RankDenominator (MulAction.stabilizer G (label i)) d)
    (X : Submodule ℂ (L2 (ι × G))) (hc : IsClosed (X : Set (L2 (ι × G))))
    (hi : IsRightInvariant X) (hx : HasDenseFiniteSupport X)
    (hs : ∀ v, ∀ x ∈ X, l2Select {p : ι × G | p.2⁻¹ • label p.1 = v} x ∈ X) :
    ∃ z : ℤ, (d : ℝ) * vnDim X = z := by
  let C := OrbitCoordinates.ofLabel G label
  let W (a : C.A) : InvariantSubspace (C.J a) (C.H a) :=
    ⟨fibreSpace _ (orbitEmbedding_injective C.r C.e C.t a) X,
      isClosed_fibreSpace _ _ X hc,
      isRightInvariant_orbit_fibre _ _ _ label C.disjoint C.transport X hi hs a⟩
  have he (a : C.A) : ∃ z : ℤ, (d : ℝ) * InvariantSubspace.dim (W a) = z := by
    have hh : RankDenominator (C.H a) d := by
      obtain ⟨i, hi'⟩ := OrbitCoordinates.ofLabel_representative (G := G) label a
      unfold OrbitCoordinates.H
      rw [show C.r a = _ from hi']
      exact hd i
    refine hh.dimension hp _ (hx.fibre _ (orbitEmbedding_injective C.r C.e C.t a) ?_)
    rw [range_orbitEmbedding C.r C.e C.t label C.disjoint C.transport]
    exact hs _
  choose z hz using he
  refine ⟨∑ a, z a, ?_⟩
  rw [vnDim_eq_sum_stabilizer C.r C.e C.t label C.disjoint C.transport X hi hs hc,
    Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun a _ => hz a

end B0194
