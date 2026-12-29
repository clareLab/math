module

public import B0182.HostKra.CornerSubcube
public import B0182.Coupling.MarginalIntegral

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

theorem measurePreserving_eval_cornerMeasure {n : ℕ} (u : cubeCornerIndices n)
    (z : cornerSupport Γ μ n) :
    MeasurePreserving (fun c => c u)
      (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X)) (μ : Measure X) :=
  ⟨measurable_pi_apply _, cornerMeasure_mem_fixedMarginals μ E hE hcover herg z u⟩

theorem continuous_setIntegral_cornerMeasure {n : ℕ} (u : cubeCornerIndices n)
    {f : X → ℝ} (hf : Measurable f) (hi : Integrable f (μ : Measure X))
    (V : cubeCornerIndices n → Set X) (hV : ∀ i, MeasurableSet (V i)) :
    Continuous fun z : cornerSupport Γ μ n =>
      ∫ c in Set.univ.pi V, f (c u)
        ∂(cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X)) := by
  classical
  refine continuous_setIntegral_of_map (measurePreserving_eval_cornerMeasure μ E hE hcover herg u)
    ?_ hf hi
  intro A hA
  let W := Function.update V u (V u ∩ A)
  have hw : ∀ i, MeasurableSet (W i) := by
    intro i
    by_cases h : i = u
    · subst i
      simpa only [W, Function.update_self] using (hV u).inter hA
    · simpa only [W, Function.update_of_ne h] using hV i
  have he : Set.univ.pi V ∩ (fun c : cubeCornerIndices n → X => c u) ⁻¹' A = Set.univ.pi W := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · rintro ⟨h, ha⟩ i
      by_cases e : i = u
      · subst i
        simpa only [W, Function.update_self] using (show c u ∈ V u ∩ A from ⟨h u, ha⟩)
      · simpa only [W, Function.update_of_ne e] using h i
    · intro h
      have hu : c u ∈ V u ∩ A := by simpa only [W, Function.update_self] using h u
      refine ⟨fun i => ?_, hu.2⟩
      by_cases e : i = u
      · exact e.symm ▸ hu.1
      · simpa only [W, Function.update_of_ne e] using h i
  rw [he]
  exact continuous_real_rectangle_cornerMeasure μ E hE hcover herg W hw

omit [Countable Γ] [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] in
theorem setIntegral_cornerDistribution_eq_zero {n : ℕ} (u : cubeCornerIndices n)
    {S : Set (Fin n → Bool)} (ho : (fun _ => false) ∈ S)
    {f : X → ℝ} (hf : Measurable f) (hi : Integrable f (μ : Measure X))
    (hz : let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
          ν[fun c => f (c u.val) | coordinateSigma S] =ᵐ[ν] 0)
    {R : Set (cubeCornerIndices n → X)} (hR : MeasurableSet R)
    (hS : MeasurableSet[coordinateSigma S]
      ((fun c : (Fin n → Bool) → X => c ∘ Subtype.val) ⁻¹' R)) :
    ∀ᵐ x ∂(μ : Measure X), ∫ c in R, f (c u) ∂cornerDistribution Γ μ n x = 0 := by
  let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
  let p := fun c : (Fin n → Bool) → X => c (fun _ => false)
  let q := fun c : (Fin n → Bool) → X => c ∘ (Subtype.val : cubeCornerIndices n → _)
  let g := R.indicator (fun c => f (c u))
  have hp : Measurable p := measurable_pi_apply _
  have hq : Measurable q := measurable_comp_right _
  have hg : Measurable g := (hf.comp (measurable_pi_apply u)).indicator hR
  have he : ν.map p = (μ : Measure X) := map_eval_cubeMeasure Γ μ _ _
  have hu : MeasurePreserving (fun c => c u.val) ν (μ : Measure X) :=
    ⟨measurable_pi_apply _, map_eval_cubeMeasure Γ μ _ _⟩
  have hi' : Integrable (fun c => f (c u.val)) ν := hu.integrable_comp_of_integrable hi
  have e : (fun c => g (q c)) = (q ⁻¹' R).indicator (fun c => f (c u.val)) := by
    funext c
    by_cases hc : q c ∈ R <;> simp only [g, Set.indicator, Set.mem_preimage, hc] <;> rfl
  have hgi : Integrable (fun c => g (q c)) ν := e.symm ▸ hi'.indicator (hq hR)
  have hc := condExp_ae_eq_integral_condDistrib hp hq.aemeasurable hg.stronglyMeasurable hgi
  have hle : mX.comap p ≤ coordinateSigma S := (measurable_coordinateSigma_apply ho).comap_le
  have hzero : ν[fun c => g (q c) | coordinateSigma S] =ᵐ[ν] 0 := by
    rw [e]
    refine (condExp_indicator hi' hS).trans ?_
    filter_upwards [hz] with c h
    by_cases hmem : c ∈ q ⁻¹' R
    · rw [Set.indicator_of_mem hmem]
      exact h
    · rw [Set.indicator_of_notMem hmem, Pi.zero_apply]
  have h0 : ν[fun c => g (q c) | mX.comap p] =ᵐ[ν] 0 := by
    refine (condExp_condExp_of_le hle (coordinateSigma_le _)).symm.trans ?_
    refine (condExp_congr_ae hzero).trans ?_
    simp
  rw [← he]
  have hm : Measurable fun x => ∫ c, g c ∂cornerDistribution Γ μ n x :=
    (hg.stronglyMeasurable.integral_kernel).measurable
  simp_rw [← integral_indicator hR]
  exact (ae_map_iff hp.aemeasurable (measurableSet_eq_fun hm measurable_const)).2
    (hc.symm.trans h0)

end B0182
