module

public import B0182.HostKra.TricubeWeight
public import B0182.Coupling.MeasureRestriction

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace Filter

section Transport

variable {ι J X : Type*} {M : MeasurableSpace X} [mX : MeasurableSpace X]
  {ν η : Measure (ι → X)} {ρ : Measure (J → X)}

theorem coordinateSigma_le_of_map_eq (e : J → ι)
    (hν : ν.map (fun c => c ∘ e) = ρ) (hη : η.map (fun c => c ∘ e) = ρ)
    {v : J} {S : Set J}
    (h : @coordinateSigma J X M {v} ≤ relativeCompletion ρ (@coordinateSigma J X M S)) :
    @coordinateSigma ι X M {e v} ≤
      relativeCompletion (ν + η) (@coordinateSigma ι X M (e '' S)) := by
  let p := fun c : ι → X => c ∘ e
  have hp : Measurable p := measurable_comp_right _
  have hm : Measurable[@coordinateSigma ι X M (e '' S), @coordinateSigma J X M S] p := by
    rw [measurable_iff_comap_le]
    unfold p
    rw [@comap_coordinateSigma _ _ X M]
  rw [@coordinateSigma_singleton _ X M] at h ⊢
  rintro _ ⟨U, hU, rfl⟩
  obtain ⟨B, hB, he⟩ := h _ ⟨U, hU, rfl⟩
  have hp₁ : MeasurePreserving p ν ρ := ⟨hp, hν⟩
  have hp₂ : MeasurePreserving p η ρ := ⟨hp, hη⟩
  exact ⟨p ⁻¹' B, hm hB, ae_add_measure_iff.2
    ⟨hp₁.quasiMeasurePreserving.ae he, hp₂.quasiMeasurePreserving.ae he⟩⟩

end Transport

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

variable {n : ℕ} {ν η : Measure (innerIndices n → X)}
  (h : ∀ w : Fin n → Bool, w ≠ (fun _ => true) → ∃ z : cornerSupport Γ μ n,
    ν.map (fun c => c ∘ innerCorner w) = cornerMeasure μ E hE hcover herg z ∧
    η.map (fun c => c ∘ innerCorner w) = cornerMeasure μ E hE hcover herg z)

include h

theorem coordinateSigma_innerCorner_le {d : ℕ} {w : Fin n → Bool}
    (hw : w ≠ fun _ => true) {a b : Fin n → Bool} (ha : a ≤ b) (ha0 : a ≠ ⊥)
    (hb : vertexWeight b = d + 1) :
    let F := @coordinateSigma (innerIndices n) X (fourierSigma Γ μ d)
    let v : cubeCornerIndices n := ⟨a, ha0⟩
    F {innerCorner w v} ≤ relativeCompletion (ν + η)
      (F (innerCorner w '' {r | r.val ≤ b ∧ r.val ≠ a})) := by
  intro F v
  obtain ⟨z, hν, hη⟩ := h w hw
  have hex := exists_cubeMorphism_Iic b
  rw [hb] at hex
  obtain ⟨φ, hm, hi, hr, ht, -⟩ := hex
  have ho := cubeMorphism_origin_of_range hm hr ht
  obtain ⟨y, hy⟩ := exists_map_cornerMeasure μ E hE hcover herg hi ho hm z
  obtain ⟨t, hta⟩ := hr.symm.subset (Set.mem_Iic.2 ha)
  let t' : cubeCornerIndices (d + 1) :=
    ⟨t, fun e => ha0 (hta.symm.trans ((congrArg φ e).trans ho))⟩
  let e := innerCorner w ∘ cornerEmbedding hi ho
  have he : e t' = innerCorner w v := congrArg (innerCorner w) (Subtype.ext hta)
  have heq (ξ : Measure (innerIndices n → X))
      (hξ : ξ.map (fun c => c ∘ innerCorner w) = cornerMeasure μ E hE hcover herg z) :
      ξ.map (fun c => c ∘ e) = cornerMeasure μ E hE hcover herg y :=
    map_comp_comp_eq hξ hy
  have ht' := cornerSigma_le_compl μ E hE hcover herg d y t'
  rw [cornerSigma_singleton] at ht'
  have H := coordinateSigma_le_of_map_eq e (heq ν hν) (heq η hη) ht'
  rw [← he]
  refine H.trans (relativeCompletion_mono _ ?_)
  refine @coordinateSigma_mono _ X (fourierSigma Γ μ d) _ _ ?_
  rintro _ ⟨r, hr', rfl⟩
  exact ⟨cornerEmbedding hi ho r, ⟨hr.subset (Set.mem_range_self _),
    fun he => hr' (hi (he.trans hta.symm))⟩, rfl⟩

end B0182
