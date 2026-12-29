module

public import B0182.HostKra.CornerEquivariance
public import B0182.Coupling.Rectangles
public import B0182.ShiftSystem.Subgroup

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory

attribute [local instance] shiftAction

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

theorem exists_measurable_leftInverse_of_injOn {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablySeparated Z] {ν : Measure X} [IsProbabilityMeasure ν]
    {f : X → Z} (hf : Measurable f) {s : Set X} (hs : MeasurableSet s) (hν : ∀ᵐ x ∂ν, x ∈ s)
    (hi : Set.InjOn f s) : ∃ r : Z → X, Measurable r ∧ ∀ᵐ x ∂ν, r (f x) = x := by
  have := hs.standardBorel
  have : Nonempty s := ⟨⟨hν.exists.choose, hν.exists.choose_spec⟩⟩
  have he : MeasurableEmbedding (f ∘ (Subtype.val : s → X)) :=
    (hf.comp measurable_subtype_coe).measurableEmbedding fun x y h =>
      Subtype.ext (hi x.property y.property h)
  refine ⟨Subtype.val ∘ he.invFun, measurable_subtype_coe.comp he.measurable_invFun, ?_⟩
  filter_upwards [hν] with x hx
  exact congrArg Subtype.val (he.leftInverse_invFun ⟨x, hx⟩)

abbrev cornerCoordinateSpace (Γ : Type*) (n : ℕ) :=
  Γ → (cubeCornerIndices n → Finset ℕ) → Set.Icc (0 : ℝ) 1

variable [Nonempty X] (Γ : Type*) [AddCommGroup Γ] [AddAction Γ X] (μ : ProbabilityMeasure X)

noncomputable def cornerCoordinates (n : ℕ) (x : X) : cornerCoordinateSpace Γ n :=
  fun γ => rectangleProbability (cornerDistribution Γ μ n) (γ +ᵥ x)

theorem cornerCoordinates_vadd (n : ℕ) (γ : Γ) (x : X) :
    cornerCoordinates Γ μ n (γ +ᵥ x) = γ +ᵥ cornerCoordinates Γ μ n x := by
  funext δ
  rw [shift_apply]
  simp only [cornerCoordinates, vadd_vadd]

variable {Γ} [Countable Γ] [MeasurableConstVAdd Γ X]

omit [Countable Γ] in
theorem measurable_cornerCoordinates (n : ℕ) :
    Measurable (cornerCoordinates Γ μ n) :=
  Measurable.of_eval fun γ => (measurable_rectangleProbability _).comp (measurable_const_vadd γ)

variable [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]
  (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem exists_measurable_leftInverse_cornerCoordinates {k : ℕ}
    (hord : Statements.IsOfOrderAtMost Γ (μ : Measure X) k) :
    ∃ r : cornerCoordinateSpace Γ (k + 1) → X, Measurable r ∧
      ∀ᵐ x ∂(μ : Measure X), r (cornerCoordinates Γ μ (k + 1) x) = x := by
  obtain ⟨r, hr, hir⟩ := exists_measurable_leftInverse_cornerDistribution μ E hE hcover hord
  let κ := cornerDistribution Γ μ (k + 1)
  have hs : MeasurableSet {x | r (κ x) = x} :=
    measurableSet_eq_fun (hr.comp κ.measurable) measurable_id
  refine exists_measurable_leftInverse_of_injOn (measurable_cornerCoordinates μ _) hs hir ?_
  intro x hx y hy hxy
  have h := congrFun hxy 0
  simp only [cornerCoordinates, zero_vadd] at h
  exact Eq.trans (Eq.symm hx) ((congrArg r (measure_eq_of_rectangleProbability_eq κ h)).trans hy)

end B0182
