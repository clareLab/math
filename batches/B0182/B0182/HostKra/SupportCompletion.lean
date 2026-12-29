module

public import B0182.HostKra.InnerUniqueness
public import B0182.HostKra.CubeSupport

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace Filter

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


include hE hcover herg hπ he in
theorem innerSupport_eq_of_eq_off_top (z z' : innerSupport μ π)
    (h : ∀ w, w ≠ (fun _ => true) → z.val.1 w = z'.val.1 w) :
    z.val.1 = z'.val.1 := by
  let ν := (innerMeasure μ E hE hcover herg π hπ z : Measure (innerIndices n → X))
  let η := (innerMeasure μ E hE hcover herg π hπ z' : Measure (innerIndices n → X))
  have hm := map_innerCorner_innerMeasure μ E hE hcover herg π hπ he
  have hc : ∀ w : Fin n → Bool, w ≠ (fun _ => true) → ∃ y : cornerSupport Γ μ n,
      ν.map (fun c => c ∘ innerCorner w) = cornerMeasure μ E hE hcover herg y ∧
      η.map (fun c => c ∘ innerCorner w) = cornerMeasure μ E hE hcover herg y := by
    intro w hw
    exact ⟨z.val.1 w, hm w z, by rw [h w hw]; exact hm w z'⟩
  funext w
  have H := map_innerCorner_eq μ E hE hcover herg hc
    (isRelativelyIndependent_innerMeasure μ E hE hcover herg π hπ z)
    (isRelativelyIndependent_innerMeasure μ E hE hcover herg π hπ z') w
  exact cornerMeasure_injective μ E hE hcover herg n
    (ProbabilityMeasure.toMeasure_injective ((hm w z).symm.trans (H.trans (hm w z'))))

include hπ in
omit [VAddInvariantMeasure Γ X μ] [MeasurableConstVAdd Γ X] in
theorem exists_innerSupport_of_mem_support {c : (Fin n → Fin 2) → cornerSupport Γ μ n}
    (hc : c ∈ ((cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map (cubeImage π)).support) :
    ∃ z : innerSupport μ π, ∀ v, c v = z.val.1 (fun i => decide (v i = 1)) := by
  let f := fun y : (Fin n → Bool) → X => π ∘ y
  let g := fun y : (Fin n → Bool) → cornerSupport Γ μ n =>
    fun v : Fin n → Fin 2 => y (fun i => decide (v i = 1))
  have hf : Measurable f := Measurable.of_eval fun i => hπ.comp (measurable_pi_apply i)
  have hg : Continuous g := continuous_pi fun _ => continuous_apply _
  have h := support_map_eq_image
    (μ := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map f) hg
  rw [Measure.map_map hg.measurable hf,
    ← image_fst_conditionalSupport (cubeMeasure Γ μ n) f (innerDistribution Γ μ n) hf] at h
  obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := h.subset hc
  exact ⟨⟨z, hz⟩, fun _ => rfl⟩

include hE hcover herg hπ he in
theorem eq_of_mem_support_cubeImage :
    let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
    let S := (ν.map (cubeImage π)).support
    ∀ c ∈ S, ∀ d ∈ S, (∀ v, v ≠ 1 → c v = d v) → c = d := by
  intro ν S c hc d hd h
  obtain ⟨z, hz⟩ := exists_innerSupport_of_mem_support μ π hπ hc
  obtain ⟨z', hz'⟩ := exists_innerSupport_of_mem_support μ π hπ hd
  have heq : z.val.1 = z'.val.1 := by
    refine innerSupport_eq_of_eq_off_top μ E hE hcover herg π hπ he z z' fun w hw => ?_
    let v := fun i => if w i then (1 : Fin 2) else 0
    have e : (fun i => decide (v i = 1)) = w := by
      funext i
      cases h : w i <;> simp [v, h]
    have hv : v ≠ 1 := fun h => hw (e.symm.trans (by simp [h]))
    have h' := (hz v).symm.trans ((h v hv).trans (hz' v))
    rwa [e] at h'
  funext v
  rw [hz, hz', heq]

end B0182
