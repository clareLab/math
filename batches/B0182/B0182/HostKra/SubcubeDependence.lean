module

public import B0182.HostKra.CornerRestriction
public import B0182.HostKra.CornerFactor

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

theorem cornerSigma_le_of_isCubeMorphism {n k : ℕ} (z : cornerSupport Γ μ n)
    (T : Set (Fin n → Bool)) {φ : (Fin (k + 1) → Bool) → Fin n → Bool}
    (hm : IsCubeMorphism φ) (hi : Function.Injective φ)
    (ho : (fun _ => false) ∉ Set.range φ) (v : Fin (k + 1) → Bool) :
    let ρ := (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X))
    let F := @cornerSigma X n (fourierSigma Γ μ k)
    (∀ w, w ≠ v → F {φ w} ≤ relativeCompletion ρ (F T)) →
      F {φ v} ≤ relativeCompletion ρ (F T) := by
  intro ρ F h
  let e : (Fin (k + 1) → Bool) ↪ cubeCornerIndices n :=
    ⟨fun w => ⟨φ w, fun he => ho ⟨w, he⟩⟩, fun _ _ he => hi (congrArg Subtype.val he)⟩
  let p := fun c : cubeCornerIndices n → X => c ∘ e
  let q := fun c : (Fin (k + 1) → Bool) → X => c ∘ cubeXor v
  let ν := (cubeMeasure Γ μ (k + 1) : Measure ((Fin (k + 1) → Bool) → X))
  have hp : MeasurePreserving p ρ ν :=
    ⟨measurable_comp_right _, map_cornerMeasure_of_isCubeMorphism μ E hE hcover herg e hm z⟩
  have hq : MeasurePreserving q ν ν :=
    ⟨measurable_comp_right _, map_comp_cubeXor_cubeMeasure μ E hE hcover _ v⟩
  let o := fun _ : Fin (k + 1) => false
  have hv : cubeXor v o = v := funext fun i => by simp [cubeXor, o]
  let r := fun c : cubeCornerIndices n → X =>
    (q (p c)) ∘ (Subtype.val : cubeCornerIndices (k + 1) → _)
  have hr : Measurable[relativeCompletion ρ (F T),
      @MeasurableSpace.pi _ (fun _ => X) (fun _ => fourierSigma Γ μ k)] r := by
    rw [measurable_iff_comap_le,
      ← @coordinateSigma_univ X (fourierSigma Γ μ k) (cubeCornerIndices (k + 1))]
    change (@coordinateSigma _ X (fourierSigma Γ μ k) Set.univ).comap
      (fun c : cubeCornerIndices n → X =>
        c ∘ (fun i : cubeCornerIndices (k + 1) => e (cubeXor v i.val))) ≤ _
    rw [@comap_coordinateSigma _ _ X (fourierSigma Γ μ k)]
    refine iSup₂_le ?_
    rintro _ ⟨i, -, rfl⟩
    have hne : cubeXor v i.val ≠ v :=
      fun h => i.property (cubeXor_injective v (h.trans hv.symm))
    have hj := h _ hne
    unfold F at hj
    change cornerSigma (fourierSigma Γ μ k) {(e (cubeXor v i.val)).val} ≤ _ at hj
    rw [cornerSigma_singleton,
      @coordinateSigma_singleton _ X (fourierSigma Γ μ k)] at hj
    exact hj
  change cornerSigma (fourierSigma Γ μ k) {(e v).val} ≤ _
  rw [cornerSigma_singleton, @coordinateSigma_singleton _ X (fourierSigma Γ μ k)]
  rintro _ ⟨U, hU, rfl⟩
  obtain ⟨A, hA, he⟩ := exists_measurableSet_corner_of_fourierSigma μ E hE hcover hU
  refine relativeCompletion_le (le_refl (relativeCompletion ρ (F T))) _
    ⟨r ⁻¹' A, hr hA, ?_⟩
  filter_upwards [(hq.comp hp).quasiMeasurePreserving.ae he] with c hc
  change c (e v) ∈ U ↔ r c ∈ A
  change c (e (cubeXor v o)) ∈ U ↔ r c ∈ A at hc
  rwa [hv] at hc

end B0182
