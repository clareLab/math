module

public import B0182.HostKra.CornerDependence
public import B0182.HostKra.CornerProjection

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace Filter

section Restriction

variable {m n : ℕ} {φ : (Fin m → Bool) → Fin n → Bool}

theorem cubeMorphism_origin_of_range {w : Fin n → Bool} (hm : IsCubeMorphism φ)
    (hr : Set.range φ = Set.Iic w) (ht : φ (fun _ => true) = w) :
    φ (fun _ => false) = fun _ => false := by
  obtain ⟨v, hv⟩ := hr.symm.subset (Set.mem_Iic.2 (bot_le : ⊥ ≤ w))
  funext i
  rcases hm i with ⟨b, hb⟩ | ⟨j, b, hb⟩
  · exact (hb _).trans ((hb v).symm.trans (congrFun hv i))
  · have h : φ (fun _ => false) ≤ w := Set.mem_Iic.mp (hr.subset (Set.mem_range_self _))
    have hi := h i
    rw [← ht, hb, hb] at hi
    cases b
    · exact hb _
    · exact (Bool.false_ne_true (le_bot_iff.mp hi).symm).elim

variable {X : Type*} {M : MeasurableSpace X} [mX : MeasurableSpace X]
  {ν : Measure (cubeCornerIndices n → X)}
  {ρ : Measure (cubeCornerIndices m → X)}

theorem cornerSigma_le_of_map (hi : Function.Injective φ)
    (ho : φ (fun _ => false) = fun _ => false)
    (hmap : ν.map (fun c => c ∘ cornerEmbedding hi ho) = ρ)
    {v : cubeCornerIndices m} {S : Set (Fin m → Bool)}
    (h : cornerSigma M {v.val} ≤ relativeCompletion (mΩ := MeasurableSpace.pi) ρ
      (cornerSigma M S)) :
    cornerSigma M {φ v.val} ≤ relativeCompletion (mΩ := MeasurableSpace.pi) ν
      (cornerSigma M (φ '' S)) := by
  let e := cornerEmbedding hi ho
  let p := fun c : cubeCornerIndices n → X => c ∘ e
  have hp : Measurable[MeasurableSpace.pi, MeasurableSpace.pi] p := measurable_comp_right _
  have he : Measurable[cornerSigma M (φ '' S), cornerSigma M S] p := by
    rw [measurable_iff_comap_le]
    unfold cornerSigma p
    rw [@comap_coordinateSigma _ _ X M]
    refine @coordinateSigma_mono _ X M _ _ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, rfl⟩
  rw [cornerSigma_singleton M v, @coordinateSigma_singleton _ X M] at h
  change cornerSigma M {(e v).val} ≤ _
  rw [cornerSigma_singleton, @coordinateSigma_singleton _ X M]
  rintro _ ⟨U, hU, rfl⟩
  obtain ⟨B, hB, hB'⟩ := h _ ⟨U, hU, rfl⟩
  refine ⟨p ⁻¹' B, he hB, ?_⟩
  have hpres : MeasurePreserving p ν ρ := ⟨hp, hmap⟩
  exact hpres.quasiMeasurePreserving.ae hB'

end Restriction

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

theorem exists_map_cornerMeasure {m n : ℕ} {φ : (Fin m → Bool) → Fin n → Bool}
    (hi : Function.Injective φ) (ho : φ (fun _ => false) = fun _ => false)
    (hm : IsCubeMorphism φ) (z : cornerSupport Γ μ n) :
    ∃ y : cornerSupport Γ μ m,
      (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X)).map
        (fun c => c ∘ cornerEmbedding hi ho) = cornerMeasure μ E hE hcover herg y := by
  let e := cornerEmbedding hi ho
  have ha := map_cornerDistribution_of_map_cubeMeasure Γ μ hi ho
    (map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover n m φ hm hi)
  let y : cornerSupport Γ μ m :=
    ⟨cornerProjection e z.val, (image_cornerSupport_of_map μ e ha).subset
      (Set.mem_image_of_mem _ z.property)⟩
  have hp : Measurable fun c : cubeCornerIndices n → X => c ∘ e := measurable_comp_right _
  let ν := (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X))
  have : IsProbabilityMeasure (ν.map (fun c => c ∘ e)) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  refine ⟨y, measure_ext_generatorRectangle fun s => ?_⟩
  rw [Measure.map_apply hp (measurableSet_generatorRectangle X s), preimage_generatorRectangle]
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  exact (real_generatorRectangle_cornerMeasure μ E hE hcover herg z _).trans
    (real_generatorRectangle_cornerMeasure μ E hE hcover herg y s).symm

theorem cornerSigma_le_of_top {n d : ℕ} (u : cubeCornerIndices n) (hd : vertexWeight u.val = d + 1)
    (z : cornerSupport Γ μ n)
    (h : ∀ y : cornerSupport Γ μ (d + 1),
      cornerSigma (fourierSigma Γ μ d) {fun _ : Fin (d + 1) => true} ≤
        relativeCompletion (cornerMeasure μ E hE hcover herg y :
          Measure (cubeCornerIndices (d + 1) → X))
          (cornerSigma (fourierSigma Γ μ d) {fun _ => true}ᶜ)) :
    cornerSigma (fourierSigma Γ μ d) {u.val} ≤
      relativeCompletion (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X))
        (cornerSigma (fourierSigma Γ μ d) (Set.Iio u.val)) := by
  have hex := exists_cubeMorphism_Iic u.val
  rw [hd] at hex
  obtain ⟨φ, hm, hi, hr, ht, he⟩ := hex
  have ho := cubeMorphism_origin_of_range hm hr ht
  obtain ⟨y, hy⟩ := exists_map_cornerMeasure μ E hE hcover herg hi ho hm z
  let t : cubeCornerIndices (d + 1) := ⟨fun _ => true, fun e => by
    have := congrFun (show (fun _ : Fin (d + 1) => true) = fun _ => false from e) 0
    contradiction⟩
  have h' := cornerSigma_le_of_map hi ho hy (v := t) (h y)
  dsimp only [t] at h'
  rwa [ht, he] at h'

end B0182
