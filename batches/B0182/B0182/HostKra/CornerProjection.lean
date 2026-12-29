module

public import B0182.HostKra.CornerMarginal
public import B0182.HostKra.CornerSupport
public import B0182.Coupling.RectangleMarginal

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory

attribute [local instance] shiftAction

variable {Γ X : Type*} {m n : ℕ}

noncomputable def cornerProjection (e : cubeCornerIndices m ↪ cubeCornerIndices n)
    (z : cornerCoordinateSpace Γ n) : cornerCoordinateSpace Γ m :=
  fun γ s => z γ (rectangleExtension e s)

theorem continuous_cornerProjection (e : cubeCornerIndices m ↪ cubeCornerIndices n) :
    Continuous (cornerProjection (Γ := Γ) e) :=
  continuous_pi fun γ => continuous_pi fun s =>
    (continuous_apply (rectangleExtension e s)).comp (continuous_apply γ)

theorem cornerProjection_vadd [AddCommGroup Γ] (e : cubeCornerIndices m ↪ cubeCornerIndices n)
    (γ : Γ) (z : cornerCoordinateSpace Γ n) :
    cornerProjection e (γ +ᵥ z) = γ +ᵥ cornerProjection e z := rfl

variable [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ]

theorem cornerProjection_ae_eq (e : cubeCornerIndices m ↪ cubeCornerIndices n)
    (h : ∀ᵐ x ∂(μ : Measure X), (cornerDistribution Γ μ n x).map
      (fun c => c ∘ e) = cornerDistribution Γ μ m x) :
    cornerProjection e ∘ cornerCoordinates Γ μ n =ᵐ[(μ : Measure X)] cornerCoordinates Γ μ m := by
  have he : ∀ᵐ x ∂(μ : Measure X), ∀ γ : Γ, (cornerDistribution Γ μ n (γ +ᵥ x)).map
      (fun c => c ∘ e) = cornerDistribution Γ μ m (γ +ᵥ x) :=
    ae_all_iff.2 fun γ => (measurePreserving_vadd γ (μ : Measure X)).quasiMeasurePreserving.ae h
  filter_upwards [he] with x hx
  funext γ s
  exact rectangleProbability_map e (hx γ) s

theorem image_cornerSupport_of_map (e : cubeCornerIndices m ↪ cubeCornerIndices n)
    (h : ∀ᵐ x ∂(μ : Measure X), (cornerDistribution Γ μ n x).map
      (fun c => c ∘ e) = cornerDistribution Γ μ m x) :
    cornerProjection e '' cornerSupport Γ μ n = cornerSupport Γ μ m := by
  have hc := continuous_cornerProjection (Γ := Γ) e
  rw [cornerSupport, cornerSupport, ← support_map_eq_image hc,
    Measure.map_map hc.measurable (measurable_cornerCoordinates μ n),
    Measure.map_congr (cornerProjection_ae_eq μ e h)]

theorem image_cornerSupport (m : ℕ) :
    cornerProjection (cornerFace m) '' cornerSupport Γ μ (m + 1) = cornerSupport Γ μ m :=
  image_cornerSupport_of_map μ _ (map_cornerFace_cornerDistribution Γ μ m)

noncomputable def cornerSupportProjection (m : ℕ) (z : cornerSupport Γ μ (m + 1)) :
    cornerSupport Γ μ m :=
  ⟨cornerProjection (cornerFace m) z.val,
    (image_cornerSupport μ m).subset (Set.mem_image_of_mem _ z.property)⟩

theorem continuous_cornerSupportProjection (m : ℕ) :
    Continuous (cornerSupportProjection (Γ := Γ) μ m) :=
  ((continuous_cornerProjection _).comp continuous_subtype_val).subtype_mk _

theorem surjective_cornerSupportProjection (m : ℕ) :
    Function.Surjective (cornerSupportProjection (Γ := Γ) μ m) := by
  intro z
  obtain ⟨y, hy, he⟩ := (image_cornerSupport μ m).symm.subset z.property
  exact ⟨⟨y, hy⟩, Subtype.ext he⟩

theorem cornerSupportProjection_vadd (m : ℕ) (γ : Γ) (z : cornerSupport Γ μ (m + 1)) :
    cornerSupportProjection μ m (γ +ᵥ z) = γ +ᵥ cornerSupportProjection μ m z :=
  Subtype.ext rfl

end B0182
