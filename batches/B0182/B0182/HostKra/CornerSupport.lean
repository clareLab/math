module

public import B0182.HostKra.CornerCoordinates
public import B0182.Coupling.Support
public import Mathlib.Topology.MetricSpace.Polish

@[expose] public section

namespace B0182

open MeasureTheory

attribute [local instance] shiftAction

variable (Γ : Type*) {X : Type*} [AddCommGroup Γ] [Countable Γ]
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)

noncomputable def cornerSupport (n : ℕ) : Set (cornerCoordinateSpace Γ n) :=
  ((μ : Measure X).map (cornerCoordinates Γ μ n)).support

omit [Countable Γ] [MeasurableConstVAdd Γ X] in
theorem isClosed_cornerSupport (n : ℕ) : IsClosed (cornerSupport Γ μ n) :=
  Measure.isClosed_support

instance (n : ℕ) : CompactSpace (cornerSupport Γ μ n) :=
  isCompact_iff_compactSpace.1 (isClosed_cornerSupport Γ μ n).isCompact

variable {Γ} [VAddInvariantMeasure Γ X μ]

theorem mapsTo_vadd_cornerSupport (n : ℕ) (γ : Γ) :
    Set.MapsTo (γ +ᵥ ·) (cornerSupport Γ μ n) (cornerSupport Γ μ n) := by
  let T := fun z : cornerCoordinateSpace Γ n => γ +ᵥ z
  have ht : Continuous T := continuous_pi fun δ => continuous_apply (δ + γ)
  let π := cornerCoordinates Γ μ n
  have hp : Measurable π := measurable_cornerCoordinates μ n
  have e : T ∘ π = π ∘ (γ +ᵥ ·) := funext fun x => (cornerCoordinates_vadd Γ μ n γ x).symm
  have h := mapsTo_support_map (μ := (μ : Measure X).map π) ht
  rw [Measure.map_map ht.measurable hp, e, ← Measure.map_map hp (measurable_const_vadd γ),
    (measurePreserving_vadd γ (μ : Measure X)).map_eq] at h
  exact h

instance (n : ℕ) : AddAction Γ (cornerSupport Γ μ n) where
  vadd γ z := ⟨γ +ᵥ z.val, mapsTo_vadd_cornerSupport μ n γ z.property⟩
  zero_vadd z := Subtype.ext (zero_vadd Γ z.val)
  add_vadd a b z := Subtype.ext (add_vadd a b z.val)

theorem continuous_vadd_cornerSupport (n : ℕ) (γ : Γ) :
    Continuous fun z : cornerSupport Γ μ n => γ +ᵥ z := by
  exact (continuous_pi fun δ => (continuous_apply (δ + γ)).comp continuous_subtype_val).subtype_mk
    (fun z => mapsTo_vadd_cornerSupport μ n γ z.property)

variable (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]
  (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem exists_equivariant_cornerSupport {k : ℕ}
    (hord : Statements.IsOfOrderAtMost Γ (μ : Measure X) k) :
    ∃ (π : X → cornerSupport Γ μ (k + 1)) (σ : cornerSupport Γ μ (k + 1) → X),
      Measurable π ∧ Measurable σ ∧ (∀ᵐ x ∂(μ : Measure X), σ (π x) = x) ∧
      (∀ γ : Γ, ∀ᵐ x ∂(μ : Measure X), π (γ +ᵥ x) = γ +ᵥ π x) ∧
      (∀ᵐ x ∂(μ : Measure X), (π x).val = cornerCoordinates Γ μ (k + 1) x) ∧
      ((μ : Measure X).map π).support = Set.univ := by
  obtain ⟨r, hr, hir⟩ := exists_measurable_leftInverse_cornerCoordinates μ E hE hcover hord
  obtain ⟨π, hπ, he⟩ := exists_measurable_support_restriction (ν := (μ : Measure X))
    (measurable_cornerCoordinates (Γ := Γ) μ (k + 1))
  refine ⟨π, r ∘ Subtype.val, hπ, hr.comp measurable_subtype_coe, ?_, ?_, he,
    support_map_restriction hπ he⟩
  · filter_upwards [he, hir] with x hx hx'
    exact (congrArg r hx).trans hx'
  · intro γ
    filter_upwards [he, (measurePreserving_vadd γ (μ : Measure X)).quasiMeasurePreserving.ae he]
      with x hx hx'
    apply Subtype.ext
    exact hx'.trans ((cornerCoordinates_vadd Γ μ (k + 1) γ x).trans
      (congrArg (γ +ᵥ ·) hx.symm))

end B0182
