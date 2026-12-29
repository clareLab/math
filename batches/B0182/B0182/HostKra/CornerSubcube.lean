module

public import B0182.HostKra.CornerMeasure
public import B0182.HostKra.CubeSeparation
public import B0182.HostKra.InvariantDistribution
public import B0182.Coupling.RectangleMarginal

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

theorem cornerMeasure_of_ae {n : ℕ} (P : Measure (cubeCornerIndices n → X) → Prop)
    (hc : IsClosed {z : cornerSupport Γ μ n | P (cornerMeasure μ E hE hcover herg z)})
    (ha : ∀ᵐ x ∂(μ : Measure X), P (cornerDistribution Γ μ n x))
    (z : cornerSupport Γ μ n) : P (cornerMeasure μ E hE hcover herg z) := by
  obtain ⟨π, hπ, he⟩ := exists_measurable_support_restriction (ν := (μ : Measure X))
    (measurable_cornerCoordinates (Γ := Γ) μ n)
  have hz : z ∈ ((μ : Measure X).map π).support := by
    rw [support_map_restriction hπ he]
    exact Set.mem_univ _
  refine Measure.support_subset_of_isClosed hc ?_ hz
  refine (ae_map_iff hπ.aemeasurable hc.measurableSet).2 ?_
  filter_upwards [cornerMeasure_ae_eq_cornerDistribution μ E hE hcover herg he, ha] with x hx hx'
  rw [hx]
  exact hx'

theorem map_cornerMeasure_of_ae {n : ℕ} {ι : Type*} [Finite ι] (e : ι ↪ cubeCornerIndices n)
    {ρ : Measure (ι → X)} [IsProbabilityMeasure ρ]
    (ha : ∀ s, MeasurableSet s → ∀ᵐ x ∂(μ : Measure X),
      (cornerDistribution Γ μ n x).map (fun c => c ∘ e) s = ρ s) (z : cornerSupport Γ μ n) :
    (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X)).map
      (fun c => c ∘ e) = ρ := by
  have hm : Measurable fun c : cubeCornerIndices n → X => c ∘ e := measurable_comp_right _
  have : IsProbabilityMeasure
      ((cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X)).map
        (fun c => c ∘ e)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine measure_ext_generatorRectangle fun s => ?_
  rw [Measure.map_apply hm (measurableSet_generatorRectangle X s), preimage_generatorRectangle]
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  have h := continuous_real_rectangle_cornerMeasure μ E hE hcover herg
    (fun i => generatorIntersection X (rectangleExtension e s i))
    (fun i => measurableSet_generatorIntersection X _)
  refine cornerMeasure_of_ae μ E hE hcover herg (fun ν =>
    ν.real (generatorRectangle X (rectangleExtension e s)) = ρ.real (generatorRectangle X s))
    (isClosed_eq h continuous_const) ?_ z
  filter_upwards [ha _ (measurableSet_generatorRectangle X s)] with x hx
  rw [Measure.map_apply hm (measurableSet_generatorRectangle X s),
    preimage_generatorRectangle] at hx
  exact congrArg ENNReal.toReal hx

theorem map_cornerMeasure_of_isCubeMorphism {n m : ℕ}
    (e : (Fin m → Bool) ↪ cubeCornerIndices n)
    (hm : IsCubeMorphism (Subtype.val ∘ e)) (z : cornerSupport Γ μ n) :
    (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X)).map
      (fun c => c ∘ e) = (cubeMeasure Γ μ m : Measure ((Fin m → Bool) → X)) := by
  let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
  let p := fun c : (Fin n → Bool) → X => c (fun _ => false)
  let q := fun c : (Fin n → Bool) → X => c ∘ (Subtype.val : cubeCornerIndices n → _)
  let R := fun c : cubeCornerIndices n → X => c ∘ e
  have hp : Measurable p := measurable_pi_apply _
  have hq : Measurable q := measurable_comp_right _
  have hr : Measurable R := measurable_comp_right _
  have he : ν.map p = (μ : Measure X) := map_eval_cubeMeasure Γ μ _ _
  have h0 : (fun _ => false) ∉ Set.range (Subtype.val ∘ e) := by
    rintro ⟨v, h⟩
    exact (e v).property h
  have hmap : ν.map (R ∘ q) = (cubeMeasure Γ μ m : Measure ((Fin m → Bool) → X)) :=
    map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover n m _ hm
      (Subtype.val_injective.comp e.injective)
  refine map_cornerMeasure_of_ae μ E hE hcover herg e (fun s hs => ?_) z
  have h₁ := condDistrib_comp (μ := ν) hp.aemeasurable hq.aemeasurable hr
  have h₂ := condDistrib_apply_eq_of_measurePreserving (ν := ν) hp (hr.comp hq)
    (Γ := Γ) (by rwa [he]) (fun γ => exists_measurePreserving_of_notMem_range μ hm h0 γ) hs
  rw [he] at h₁
  rw [he, hmap] at h₂
  filter_upwards [h₁, h₂] with x hx hy
  rw [hx, Kernel.map_apply _ hr] at hy
  exact hy

end B0182
