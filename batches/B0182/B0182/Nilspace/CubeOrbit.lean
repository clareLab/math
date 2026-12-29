module

public import B0182.Nilspace.EnvelopingSemigroup
public import B0182.Nilspace.DynamicalErgodicity

@[expose] public section

namespace B0182

open B0058 MeasureTheory

variable {Γ Z : Type*} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]

theorem exists_denseRange_vadd_of_full_support [Countable Γ] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] {X : Type*} [MeasurableSpace X] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] {μ : Measure X} [IsProbabilityMeasure μ]
    (herg : Statements.IsErgodicAction Γ μ) {π : X → Z} (hπ : Measurable π)
    (he : ∀ γ : Γ, ∀ᵐ x ∂μ, π (γ +ᵥ x) = γ +ᵥ π x)
    (hs : (μ.map π).support = Set.univ) : ∃ z : Z, DenseRange fun γ : Γ => γ +ᵥ z := by
  obtain ⟨B, hb, hn, hB⟩ := TopologicalSpace.exists_countable_basis Z
  have : Countable B := hb
  have ha (U : B) : ∀ᵐ x ∂μ, ∃ γ : Γ, π (γ +ᵥ x) ∈ U.val := by
    have hu := hB.isOpen U.property
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr
      (show U.val ≠ ∅ from fun e => hn (e ▸ U.property))
    refine ae_exists_vadd_mem_of_measure_ne_zero herg (hπ hu.measurableSet) ?_
    rw [← Measure.map_apply hπ hu.measurableSet]
    exact ((Measure.mem_support_iff_forall z).1 (by rw [hs]; trivial)
      _ (hu.mem_nhds hz)).ne'
  obtain ⟨x, hx, hx'⟩ := ((ae_all_iff.2 ha).and (ae_all_iff.2 he)).exists
  refine ⟨π x, fun z => mem_closure_iff.2 fun W hW hw => ?_⟩
  obtain ⟨U, hu, _, hsub⟩ := hB.mem_nhds_iff.1 (hW.mem_nhds hw)
  obtain ⟨γ, hγ⟩ := hx ⟨U, hu⟩
  exact ⟨_, hsub hγ, γ, (hx' γ).symm⟩

theorem exists_cubeEnvelopingSemigroup_apply [CompactSpace Z] [T2Space Z]
    (hc : ∀ γ : Γ, Continuous fun z : Z => γ +ᵥ z) {z : Z}
    (hd : DenseRange fun γ : Γ => γ +ᵥ z) {n : ℕ} {c : (Fin n → Fin 2) → Z}
    (h : c ∈ dynamicalCubes Γ n) :
    ∃ f ∈ cubeEnvelopingSemigroup Γ n, ∀ v, f v z = c v := by
  let L := fun f : (Fin n → Fin 2) → Z → Z => fun v => f v z
  have hL : Continuous L := continuous_pi fun v => (continuous_apply z).comp (continuous_apply v)
  have he : IsClosed (L '' cubeEnvelopingSemigroup Γ n) :=
    (isClosed_closure.isCompact.image hL).isClosed
  suffices c ∈ L '' cubeEnvelopingSemigroup Γ n by
    obtain ⟨f, hf, e⟩ := this
    exact ⟨f, hf, congrFun e⟩
  refine closure_minimal ?_ he h
  rintro _ ⟨y, a, u, rfl⟩
  have ht : Continuous fun x : Z => fun v => parallelepiped a u v +ᵥ x :=
    continuous_pi fun v => hc _
  refine closure_minimal ?_ (he.preimage ht) (hd y)
  rintro _ ⟨γ, rfl⟩
  refine ⟨_, mem_cubeEnvelopingSemigroup (a + γ) u, funext fun v => ?_⟩
  change parallelepiped (a + γ) u v +ᵥ z = parallelepiped a u v +ᵥ γ +ᵥ z
  rw [← add_vadd, parallelepiped, parallelepiped, add_right_comm]

end B0182
