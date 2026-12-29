module

public import B0182.HostKra.InnerMarginal
public import B0182.Coupling.ConditionalSupport

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

  {n : ℕ} (π : X → cornerSupport Γ μ n) (hπ : Measurable π)
  (he : ∀ᵐ x ∂(μ : Measure X), (π x).val = cornerCoordinates Γ μ n x)

local instance : BorelSpace (cornerSupport Γ μ n) := by
  unfold cornerSupport cornerCoordinateSpace
  infer_instance

local instance : SecondCountableTopology (cornerSupport Γ μ n) := by
  unfold cornerSupport cornerCoordinateSpace
  infer_instance

local instance : BorelSpace ((Fin n → Bool) → cornerSupport Γ μ n) := by infer_instance

noncomputable abbrev innerSupport :=
  conditionalSupport (cubeMeasure Γ μ n) (fun c => π ∘ c) (innerDistribution Γ μ n)

noncomputable abbrev innerMeasure (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]
    (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
    (herg : Statements.IsErgodicAction Γ (μ : Measure X))
    (π : X → cornerSupport Γ μ n) (hπ : Measurable π) (z : innerSupport μ π) :=
  conditionalMeasure (cubeMeasure Γ μ n) (fun c => π ∘ c) (innerDistribution Γ μ n) μ
    (Measurable.of_eval fun i => hπ.comp (measurable_pi_apply i))
    (map_eval_innerDistribution μ E hE hcover herg n) z

theorem measurePreserving_eval_innerMeasure (u : innerIndices n) (z : innerSupport μ π) :
    MeasurePreserving (fun c => c u) (innerMeasure μ E hE hcover herg π hπ z :
      Measure (innerIndices n → X)) (μ : Measure X) :=
  ⟨measurable_pi_apply _, conditionalMeasure_mem_fixedMarginals _ _ _ _ _ _ z u⟩

theorem continuous_real_rectangle_innerMeasure (V : innerIndices n → Set X)
    (hV : ∀ i, MeasurableSet (V i)) :
    Continuous fun z : innerSupport μ π =>
      (innerMeasure μ E hE hcover herg π hπ z : Measure (innerIndices n → X)).real
        (Set.univ.pi V) :=
  continuous_real_rectangle_conditionalMeasure (cubeMeasure Γ μ n) (fun c => π ∘ c)
    (innerDistribution Γ μ n) μ (Measurable.of_eval fun i => hπ.comp (measurable_pi_apply i))
    (map_eval_innerDistribution μ E hE hcover herg n) V hV

include he in
theorem map_innerCorner_innerMeasure (w : Fin n → Bool) (z : innerSupport μ π) :
    (innerMeasure μ E hE hcover herg π hπ z : Measure (innerIndices n → X)).map
      (fun c => c ∘ innerCorner w) = cornerMeasure μ E hE hcover herg (z.val.1 w) := by
  let R := fun c : innerIndices n → X => c ∘ innerCorner w
  have hr : Measurable R := measurable_comp_right _
  have : IsProbabilityMeasure
      ((innerMeasure μ E hE hcover herg π hπ z : Measure (innerIndices n → X)).map R) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  refine measure_ext_generatorRectangle fun s => ?_
  have hA := measurableSet_generatorRectangle X s
  rw [Measure.map_apply hr hA, preimage_generatorRectangle]
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  let V := fun i => generatorIntersection X (rectangleExtension (innerCorner w) s i)
  have hc := continuous_real_rectangle_innerMeasure μ E hE hcover herg π hπ V
    (fun i => measurableSet_generatorIntersection X _)
  have hd := continuous_real_rectangle_cornerMeasure μ E hE hcover herg
    (fun i => generatorIntersection X (s i)) (fun i => measurableSet_generatorIntersection X _)
  have hf : Measurable (fun c : (Fin n → Bool) → X => π ∘ c) :=
    Measurable.of_eval fun i => hπ.comp (measurable_pi_apply i)
  refine holds_on_conditionalSupport _ _ _ hf _ (isClosed_eq hc
    (hd.comp ((continuous_apply w).comp (continuous_fst.comp continuous_subtype_val)))) ?_ z
  have hp : MeasurePreserving (fun c => c w)
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) (μ : Measure X) :=
    ⟨measurable_pi_apply _, map_eval_cubeMeasure Γ μ n w⟩
  filter_upwards [real_innerCorner_innerDistribution μ E hE hcover w hA,
    hp.quasiMeasurePreserving.ae (cornerMeasure_ae_eq_cornerDistribution μ E hE hcover herg he)]
    with y hy hy'
  intro a ha
  have h₁ : (innerMeasure μ E hE hcover herg π hπ a : Measure (innerIndices n → X)) =
      innerDistribution Γ μ n y := conditionalMeasure_eq _ _ _ μ hf _ a y ha
  change (innerMeasure μ E hE hcover herg π hπ a : Measure (innerIndices n → X)).real
    (generatorRectangle X (rectangleExtension (innerCorner w) s)) =
      (cornerMeasure μ E hE hcover herg (a.val.1 w) :
        Measure (cubeCornerIndices n → X)).real (generatorRectangle X s)
  rw [h₁, ha]
  rw [preimage_generatorRectangle] at hy
  exact hy.trans (congrArg (fun ν : Measure (cubeCornerIndices n → X) =>
    ν.real (generatorRectangle X s)) hy'.symm)

end B0182
